module

public import PaperLib.Analysis.PositiveOperator.Cordes
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.GeometricMean

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Kubo–Ando Weighted Means and Furuichi Kantorovich-Type Refinements

This module develops Kubo–Ando weighted arithmetic and geometric means in unital $C^*$-algebras,
together with Furuichi's Kantorovich-type exponential refinements of the operator and scalar Young
inequalities:

1. `CStarAlgebra.weightedArithMean`: `(1 - ν) • a + ν • b` with its algebraic `@[simp]` API.
2. `CStarAlgebra.weightedGeomMean`: the Kubo–Ando weighted geometric mean
   `CFC.conjSqrt a (CFC.conjSqrt a⁻¹ʳ b ^ ν)`, nonnegativity, endpoint identities, coincidence with
   `TauCeti.geometricMean` at `ν = 1 / 2`, strict positivity equivalences, and the operator Young
   inequality `weightedGeomMean ν a b ≤ weightedArithMean ν a b`.
3. `CStarAlgebra.expR`: the $r$-exponential `(1 + r * x) ^ r⁻¹` with basic `@[simp]` rules and
   Bernoulli bounds `expR r x ≤ (1 - x)⁻¹` (`r ∈ [-1, 0)`) and `1 + x ≤ expR r x` (`r ∈ (0, 1]`).
4. Furuichi Kantorovich-type lower and upper refinements for operators whose spectra lie in disjoint
   separated intervals (`m ≤ T ≤ m' < M' ≤ S ≤ M` or symmetrically) via conjugation by `CFC.sqrt T`,
   together with scalar specializations in `Real` including the midpoint `[1 / 2]` constant bound.
5. `ContinuousLinearMap.exists_furuichi_strict_finTwo`: non-vacuity and strict separation witness
   on `EuclideanSpace ℂ (Fin 2)` using noncommuting strictly positive $2 \times 2$ operators.

## Main declarations

* `CStarAlgebra.weightedArithMean`
* `CStarAlgebra.weightedArithMean_def`
* `CStarAlgebra.weightedArithMean_zero`
* `CStarAlgebra.weightedArithMean_one`
* `CStarAlgebra.weightedArithMean_self`
* `CStarAlgebra.weightedArithMean_zero_left`
* `CStarAlgebra.weightedArithMean_zero_right`
* `CStarAlgebra.weightedArithMean_one_sub`
* `CStarAlgebra.weightedArithMean_nonneg`
* `CStarAlgebra.weightedGeomMean`
* `CStarAlgebra.weightedGeomMean_def`
* `CStarAlgebra.weightedGeomMean_nonneg`
* `CStarAlgebra.zero_weightedGeomMean`
* `CStarAlgebra.weightedGeomMean_zero`
* `CStarAlgebra.weightedGeomMean_one`
* `CStarAlgebra.weightedGeomMean_self`
* `CStarAlgebra.weightedGeomMean_one_half_eq_geometricMean`
* `CStarAlgebra.isStrictlyPositive_weightedGeomMean`
* `CStarAlgebra.isStrictlyPositive_weightedGeomMean_iff`
* `CStarAlgebra.isStrictlyPositive_weightedGeomMean_iff_of_nonneg`
* `CStarAlgebra.weightedGeomMean_le_weightedArithMean`
* `CStarAlgebra.expR`
* `CStarAlgebra.expR_def`
* `CStarAlgebra.expR_zero_left`
* `CStarAlgebra.expR_zero_right`
* `CStarAlgebra.expR_one`
* `CStarAlgebra.expR_neg_one`
* `CStarAlgebra.expR_nonneg`
* `CStarAlgebra.expR_pos`
* `CStarAlgebra.expR_le_expR_neg_one`
* `CStarAlgebra.one_add_le_expR`
* `Real.weightedGeomMean_le_weightedArithMean_furuichi`
* `Real.weightedArithMean_le_weightedGeomMean_furuichi`
* `Real.sqrt_mul_le_arithMean_furuichi`
* `CStarAlgebra.expR_smul_weightedGeomMean_le_weightedArithMean`
* `CStarAlgebra.weightedArithMean_le_expR_smul_weightedGeomMean`
* `ContinuousLinearMap.exists_furuichi_strict_finTwo`

## References

* M. H. M Rashid, Feras Bani-Ahmad, *An estimate for the numerical radius of the Hilbert space
  operators and a numerical radius inequality*, arXiv:2307.11135 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Ring
open scoped InnerProductSpace NNReal CStarAlgebra

namespace CStarAlgebra

section WeightedArithMean

variable {A : Type*} [AddCommMonoid A] [Module ℝ A]

/-- The `ν`-weighted arithmetic mean `(1 - ν) • a + ν • b`. -/
def weightedArithMean (ν : ℝ) (a b : A) : A := (1 - ν) • a + ν • b

theorem weightedArithMean_def (ν : ℝ) (a b : A) :
    weightedArithMean ν a b = (1 - ν) • a + ν • b := by rfl

@[simp]
theorem weightedArithMean_zero (a b : A) : weightedArithMean 0 a b = a := by
  simp [weightedArithMean_def]

@[simp]
theorem weightedArithMean_one (a b : A) : weightedArithMean 1 a b = b := by
  simp [weightedArithMean_def]

@[simp]
theorem weightedArithMean_self (ν : ℝ) (a : A) : weightedArithMean ν a a = a := by
  simp [weightedArithMean_def, ← add_smul]

@[simp]
theorem weightedArithMean_zero_left (ν : ℝ) (b : A) :
    weightedArithMean ν (0 : A) b = ν • b := by
  simp [weightedArithMean_def]

@[simp]
theorem weightedArithMean_zero_right (ν : ℝ) (a : A) :
    weightedArithMean ν a 0 = (1 - ν) • a := by
  simp [weightedArithMean_def]

@[simp]
theorem weightedArithMean_one_sub (ν : ℝ) (a b : A) :
    weightedArithMean (1 - ν) a b = weightedArithMean ν b a := by
  simp [weightedArithMean_def, add_comm]

/-- The weighted arithmetic mean of nonnegative elements is nonnegative for `ν ∈ [0, 1]`. -/
theorem weightedArithMean_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) {a b : A}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ weightedArithMean ν a b := by
  rw [weightedArithMean_def]
  exact add_nonneg (smul_nonneg (sub_nonneg.mpr hν.2) ha) (smul_nonneg hν.1 hb)

end WeightedArithMean

section WeightedGeomMean

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The Kubo–Ando `ν`-weighted geometric mean `CFC.conjSqrt a (CFC.conjSqrt a⁻¹ʳ b ^ ν)` for a
strictly positive element `a` and a nonnegative element `b`. -/
noncomputable def weightedGeomMean (ν : ℝ) (a b : A) : A :=
  CFC.conjSqrt a (CFC.conjSqrt a⁻¹ʳ b ^ ν)

theorem weightedGeomMean_def (ν : ℝ) (a b : A) :
    weightedGeomMean ν a b = CFC.conjSqrt a (CFC.conjSqrt a⁻¹ʳ b ^ ν) := by rfl

@[simp]
theorem weightedGeomMean_nonneg (ν : ℝ) (a b : A) : 0 ≤ weightedGeomMean ν a b :=
  TauCeti.conjSqrt_nonneg a CFC.rpow_nonneg

@[simp]
theorem zero_weightedGeomMean (ν : ℝ) (b : A) : weightedGeomMean ν (0 : A) b = 0 := by
  simp [weightedGeomMean_def, CFC.conjSqrt_apply]

@[simp]
theorem weightedGeomMean_zero {a b : A} (ha : 0 ≤ a := by cfc_tac)
    (hb : 0 ≤ b := by cfc_tac) :
    weightedGeomMean 0 a b = a := by
  have hc : 0 ≤ CFC.conjSqrt a⁻¹ʳ b := TauCeti.conjSqrt_nonneg a⁻¹ʳ hb
  rw [weightedGeomMean_def, CFC.rpow_zero _ hc, CFC.conjSqrt_one a ha]

@[simp]
theorem weightedGeomMean_one {a b : A} (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : 0 ≤ b := by cfc_tac) :
    weightedGeomMean 1 a b = b := by
  have hc : 0 ≤ CFC.conjSqrt a⁻¹ʳ b := TauCeti.conjSqrt_nonneg a⁻¹ʳ hb
  rw [weightedGeomMean_def, CFC.rpow_one _ hc, CFC.conjSqrt_conjSqrt_ringInverse a b ha]

@[simp]
theorem weightedGeomMean_self (ν : ℝ) {a : A} (ha : IsStrictlyPositive a := by cfc_tac) :
    weightedGeomMean ν a a = a := by
  rw [weightedGeomMean_def, CFC.conjSqrt_ringInverse_self a ha, CFC.one_rpow,
    CFC.conjSqrt_one a ha.nonneg]

/-- At weight `ν = 1 / 2`, `weightedGeomMean` coincides with `TauCeti.geometricMean`. -/
theorem weightedGeomMean_one_half_eq_geometricMean (a b : A) :
    weightedGeomMean (1 / 2) a b = TauCeti.geometricMean a b := by
  rw [weightedGeomMean_def, TauCeti.geometricMean_def, CFC.sqrt_eq_rpow]

/-- The weighted geometric mean of two strictly positive elements is strictly positive. -/
theorem isStrictlyPositive_weightedGeomMean {ν : ℝ} {a b : A}
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsStrictlyPositive b := by cfc_tac) :
    IsStrictlyPositive (weightedGeomMean ν a b) := by
  rw [weightedGeomMean_def, CFC.isStrictlyPositive_conjSqrt_iff a _ ha]
  have hc : IsStrictlyPositive (CFC.conjSqrt a⁻¹ʳ b) :=
    (CFC.isStrictlyPositive_conjSqrt_iff a⁻¹ʳ b ha.ringInverse).mpr hb
  exact IsStrictlyPositive.rpow _ ν hc

/-- For `ν ≠ 0` and strictly positive `a`, `weightedGeomMean ν a b` is strictly positive if and
only if `b` is strictly positive. -/
theorem isStrictlyPositive_weightedGeomMean_iff {ν : ℝ} (hν : ν ≠ 0) {a b : A}
    (ha : IsStrictlyPositive a := by cfc_tac) :
    IsStrictlyPositive (weightedGeomMean ν a b) ↔ IsStrictlyPositive b := by
  refine ⟨fun h ↦ ?_, fun hb ↦ isStrictlyPositive_weightedGeomMean ha hb⟩
  rw [weightedGeomMean_def, CFC.isStrictlyPositive_conjSqrt_iff a _ ha] at h
  rw [← CFC.isStrictlyPositive_conjSqrt_iff a⁻¹ʳ b ha.ringInverse]
  nontriviality A
  set c : A := CFC.conjSqrt a⁻¹ʳ b
  have hc_nn : 0 ≤ c := by
    by_contra hnc
    have hzero : c ^ ν = 0 := by
      rw [CFC.rpow_def]
      exact cfc_apply_of_not_predicate c hnc
    rw [hzero] at h
    exact not_isUnit_zero h.isUnit
  have hc_unit : IsUnit c := (CFC.isUnit_rpow_iff c ν hν hc_nn).mp h.isUnit
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨hc_nn, hc_unit⟩

/-- For `ν ∈ [0, 1]`, strictly positive `a`, and nonnegative `b`, `weightedGeomMean ν a b` is
strictly positive if and only if `ν = 0` or `b` is strictly positive. -/
theorem isStrictlyPositive_weightedGeomMean_iff_of_nonneg {ν : ℝ}
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) {a b : A}
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : 0 ≤ b := by cfc_tac) :
    IsStrictlyPositive (weightedGeomMean ν a b) ↔ ν = 0 ∨ IsStrictlyPositive b := by
  rcases eq_or_ne ν 0 with rfl | hne
  · simp [weightedGeomMean_zero ha.nonneg hb, ha]
  · simp [hne, isStrictlyPositive_weightedGeomMean_iff hne ha]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma cfc_affine_eq {X : A} (hX : IsSelfAdjoint X) (a b : ℝ) :
    a • (1 : A) + b • X = cfc (fun x : ℝ ↦ a + b * x) X := by
  symm
  calc
    cfc (fun x : ℝ ↦ a + b * x) X = cfc (fun x : ℝ ↦ a + b • id x) X := rfl
    _ = cfc (fun _ : ℝ ↦ a) X + cfc (fun x : ℝ ↦ b • id x) X :=
      cfc_add (R := ℝ) (f := fun _ ↦ a) (g := fun x ↦ b • id x) (a := X)
        continuousOn_const (by fun_prop)
    _ = algebraMap ℝ A a + b • cfc id X := by
      rw [cfc_const (R := ℝ) a X, cfc_smul (R := ℝ) b id X continuousOn_id]
    _ = a • (1 : A) + b • X := by
      rw [Algebra.algebraMap_eq_smul_one, cfc_id ℝ X]

private lemma cfc_const_mul_rpow {X : A} (hX : IsStrictlyPositive X) (c ν : ℝ) :
    c • (X ^ ν) = cfc (fun x : ℝ ↦ c * x ^ ν) X := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ ν) (spectrum ℝ X) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hX.spectrum_pos hx).ne'
  rw [CFC.rpow_eq_cfc_real hX.nonneg, ← cfc_smul (R := ℝ) c (fun x : ℝ ↦ x ^ ν) X hcont]
  rfl

/-- **Operator Young inequality**: for `IsStrictlyPositive a`, `0 ≤ b`, and `ν ∈ [0, 1]`,
`weightedGeomMean ν a b ≤ weightedArithMean ν a b`. -/
theorem weightedGeomMean_le_weightedArithMean {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    {a b : A} (ha : IsStrictlyPositive a := by cfc_tac) (hb : 0 ≤ b := by cfc_tac) :
    weightedGeomMean ν a b ≤ weightedArithMean ν a b := by
  set c : A := CFC.conjSqrt a⁻¹ʳ b
  have hc : 0 ≤ c := TauCeti.conjSqrt_nonneg a⁻¹ʳ hb
  have hcont_pow : ContinuousOn (fun x : ℝ ↦ x ^ ν) (spectrum ℝ c) :=
    ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hν.1
  have hcont_lin : ContinuousOn (fun x : ℝ ↦ (1 - ν) + ν * x) (spectrum ℝ c) := by fun_prop
  have hle_c : c ^ ν ≤ (1 - ν) • (1 : A) + ν • c := by
    rw [CFC.rpow_eq_cfc_real hc, cfc_affine_eq hc.isSelfAdjoint (1 - ν) ν,
      cfc_le_iff _ _ c hcont_pow hcont_lin hc.isSelfAdjoint]
    intro x hx
    have hx_nn : 0 ≤ x := spectrum_nonneg_of_nonneg hc hx
    have hbern := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hν.1 hν.2
    rw [show (1 : ℝ) + (x - 1) = x by ring] at hbern
    linarith
  calc
    weightedGeomMean ν a b = CFC.conjSqrt a (c ^ ν) := rfl
    _ ≤ CFC.conjSqrt a ((1 - ν) • (1 : A) + ν • c) := CFC.conjSqrt_monotone hle_c
    _ = (1 - ν) • CFC.conjSqrt a 1 + ν • CFC.conjSqrt a c := by
      rw [map_add, map_smul, map_smul]
    _ = weightedArithMean ν a b := by
      rw [CFC.conjSqrt_one a ha.nonneg, show c = CFC.conjSqrt a⁻¹ʳ b from rfl,
        CFC.conjSqrt_conjSqrt_ringInverse a b ha, weightedArithMean_def]

end WeightedGeomMean

section ExpR

/-- The Tsallis / `r`-exponential `(1 + r * x) ^ r⁻¹`. -/
noncomputable def expR (r x : ℝ) : ℝ := (1 + r * x) ^ r⁻¹

theorem expR_def (r x : ℝ) : expR r x = (1 + r * x) ^ r⁻¹ := by rfl

@[simp]
theorem expR_zero_left (x : ℝ) : expR 0 x = 1 := by
  simp [expR_def]

@[simp]
theorem expR_zero_right (r : ℝ) : expR r 0 = 1 := by
  simp [expR_def]

@[simp]
theorem expR_one (x : ℝ) : expR 1 x = 1 + x := by
  simp [expR_def]

@[simp]
theorem expR_neg_one (x : ℝ) : expR (-1) x = (1 - x)⁻¹ := by
  rw [expR_def, inv_neg, inv_one, Real.rpow_neg_one, neg_one_mul, ← sub_eq_add_neg]

/-- `expR r x` is nonnegative whenever `0 ≤ 1 + r * x`. -/
theorem expR_nonneg {r x : ℝ} (h : 0 ≤ 1 + r * x) : 0 ≤ expR r x :=
  Real.rpow_nonneg h _

/-- `expR r x` is strictly positive whenever `0 < 1 + r * x`. -/
theorem expR_pos {r x : ℝ} (h : 0 < 1 + r * x) : 0 < expR r x :=
  Real.rpow_pos_of_pos h _

/-- Bernoulli upper bound `expR r x ≤ (1 - x)⁻¹` for `r ∈ [-1, 0)` and `x ∈ [0, 1)`. -/
theorem expR_le_expR_neg_one {r x : ℝ} (hr : r ∈ Set.Ico (-1 : ℝ) 0)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    expR r x ≤ (1 - x)⁻¹ := by
  have hr_neg : r < 0 := hr.2
  have hr_ne : r ≠ 0 := hr_neg.ne
  have h1_le : 1 ≤ (-r)⁻¹ := one_le_inv₀ (neg_pos.mpr hr_neg) |>.mpr (neg_le.mpr hr.1)
  have hrx_ge : -1 ≤ r * x := by nlinarith [hr.1, hx.1, hx.2]
  have hbase_pos : 0 < 1 + r * x := by nlinarith [hr.1, hx.1, hx.2]
  have hbern : 1 + (-r)⁻¹ * (r * x) ≤ (1 + r * x) ^ (-r)⁻¹ :=
    one_add_mul_self_le_rpow_one_add hrx_ge h1_le
  have hleft : 1 + (-r)⁻¹ * (r * x) = 1 - x := by
    field_simp [hr_ne]
    ring
  rw [hleft] at hbern
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hinv := inv_anti₀ h1x_pos hbern
  have hr_inv : r⁻¹ = -(-r)⁻¹ := by simp
  rw [expR_def, hr_inv, Real.rpow_neg hbase_pos.le]
  exact hinv

/-- Bernoulli lower bound `1 + x ≤ expR r x` for `r ∈ (0, 1]` and `0 ≤ x`. -/
theorem one_add_le_expR {r x : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hx : 0 ≤ x) :
    1 + x ≤ expR r x := by
  have hr_pos : 0 < r := hr.1
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have h1_le : 1 ≤ r⁻¹ := one_le_inv₀ hr_pos |>.mpr hr.2
  have hrx_ge : -1 ≤ r * x := by nlinarith [hr_pos, hx]
  have hbern := one_add_mul_self_le_rpow_one_add hrx_ge h1_le
  have hleft : 1 + r⁻¹ * (r * x) = 1 + x := by
    field_simp [hr_ne]
  rwa [hleft] at hbern

end ExpR

end CStarAlgebra

namespace Real

section ScalarFuruichi

private lemma furuichi_ratio_monotoneOn {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    MonotoneOn (fun x : ℝ ↦ ((1 - ν) + ν * x) * x ^ (-ν)) (Set.Ici 1) := by
  let f' : ℝ → ℝ := fun x ↦ ν * x ^ (-ν) + ((1 - ν) + ν * x) * ((-ν) * x ^ (-ν - 1))
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici 1) ?_ ?_ ?_
  · refine (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul ?_
    exact continuousOn_id.rpow_const fun x hx ↦
      Or.inl (by dsimp; linarith [Set.mem_Ici.mp hx])
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 - ν) + ν * y) (0 + (0 * x + ν * 1)) x :=
      (hasDerivAt_const x (1 - ν)).fun_add ((hasDerivAt_const x ν).fun_mul (hasDerivAt_id' x))
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (-ν)) (1 * (-ν) * x ^ (-ν - 1)) x :=
      (hasDerivAt_id' x).rpow_const (Or.inl hx_ne)
    convert (h1.fun_mul h2).hasDerivWithinAt using 1
    dsimp only [f']
    ring
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := Set.mem_Ioi.mp hx
    have hx_pos : 0 < x := by linarith
    have hpow : x ^ (-ν) = x * x ^ (-ν - 1) := by
      calc
        x ^ (-ν) = x ^ ((-ν - 1) + 1) := by ring_nf
        _ = x ^ (-ν - 1) * x := Real.rpow_add_one hx_pos.ne' _
        _ = x * x ^ (-ν - 1) := mul_comm _ _
    have hid : f' x = ν * (1 - ν) * (x - 1) * x ^ (-ν - 1) := by
      dsimp only [f']
      rw [hpow]
      ring
    rw [hid]
    have h1 : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
    have h2 : 0 ≤ x - 1 := sub_nonneg.mpr hx1.le
    have h3 : 0 ≤ x ^ (-ν - 1) := Real.rpow_nonneg hx_pos.le _
    exact mul_nonneg (mul_nonneg (mul_nonneg hν.1 h1) h2) h3

private lemma rpow_sub_one_le_furuichi_lower {ν t : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (1 - t) ^ (1 - ν) ≤ (1 - (1 - ν) * t) * (1 - (ν * (1 - ν) / 2) * t ^ 2) := by
  set c : ℝ := ν * (1 - ν) / 2
  set g : ℝ → ℝ := fun s ↦ (1 - (1 - ν) * s) * (1 - c * s ^ 2) - (1 - s) ^ (1 - ν)
  let g' : ℝ → ℝ := fun s ↦
    -(1 - ν) * (1 - c * s ^ 2) + (1 - (1 - ν) * s) * (-(2 * c * s)) +
      (1 - ν) * (1 - s) ^ (-ν)
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Ico 0 1) ?_ ?_ ?_
    · refine ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
        (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2)))).sub ?_
      exact (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
        Or.inl (by dsimp; linarith [(Set.mem_Ico.mp hs).2])
    · intro s hs
      rw [interior_Ico] at hs
      have hs1 : s < 1 := (Set.mem_Ioo.mp hs).2
      have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.ne'
      have hA : HasDerivAt (fun y : ℝ ↦ 1 - (1 - ν) * y) (0 - (0 * s + (1 - ν) * 1)) s :=
        (hasDerivAt_const s 1).fun_sub ((hasDerivAt_const s (1 - ν)).fun_mul (hasDerivAt_id' s))
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (1 * s + s * 1) s := by
        simpa only [← sq] using (hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)
      have hB : HasDerivAt (fun y : ℝ ↦ 1 - c * y ^ 2)
          (0 - (0 * s ^ 2 + c * (1 * s + s * 1))) s :=
        (hasDerivAt_const s 1).fun_sub ((hasDerivAt_const s c).fun_mul hsq)
      have hC : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (1 - ν))
          ((0 - 1) * (1 - ν) * (1 - s) ^ (1 - ν - 1)) s :=
        ((hasDerivAt_const s 1).fun_sub (hasDerivAt_id' s)).rpow_const (Or.inl h1s_ne)
      convert ((hA.fun_mul hB).fun_sub hC).hasDerivWithinAt using 1
      dsimp only [g']
      rw [show (1 : ℝ) - ν - 1 = -ν by ring]
      ring
    · intro s hs
      rw [interior_Ico] at hs
      have hs0 : 0 < s := (Set.mem_Ioo.mp hs).1
      have hs1 : s < 1 := (Set.mem_Ioo.mp hs).2
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
      have hbern : (1 - s) ^ ν ≤ 1 - ν * s := by
        simpa [sub_eq_add_neg, mul_neg] using
          rpow_one_add_le_one_add_mul_self (s := -s) (by linarith) hν.1 hν.2
      have h1νs_pos : 0 < 1 - ν * s := by nlinarith [hν.2, hs0, hs1]
      have hinv1 : (1 - ν * s)⁻¹ ≤ (1 - s) ^ (-ν) := by
        rw [Real.rpow_neg h1s_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h1s_pos ν) hbern
      have hinv2 : 1 + ν * s ≤ (1 - ν * s)⁻¹ := by
        rw [← one_div, le_div_iff₀ h1νs_pos]
        nlinarith [sq_nonneg (ν * s)]
      have hpos_pow : 0 ≤ (1 - s) ^ (-ν) - 1 - ν * s := by linarith
      have hid : g' s =
          (1 - ν) * ((1 - s) ^ (-ν) - 1 - ν * s + (3 / 2 : ℝ) * (1 - ν) * ν * s ^ 2) := by
        dsimp only [g', c]
        ring
      rw [hid]
      have h1 : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
      have h2 : 0 ≤ (3 / 2 : ℝ) * (1 - ν) * ν * s ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) hν.1) (sq_nonneg s)
      exact mul_nonneg h1 (add_nonneg hpos_pow h2)
  have hle := hmono (Set.left_mem_Ico.mpr zero_lt_one) ht ht.1
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hle
  exact sub_nonneg.mp hle

private lemma furuichi_lower_ge_one {ν h₁ x : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (hh₁ : 1 < h₁) (hx : h₁ ≤ x) :
    (1 - (ν * (1 - ν) / 2) * ((h₁ - 1) / h₁) ^ 2)⁻¹ * x ^ ν ≤ (1 - ν) + ν * x := by
  have hh₁_pos : 0 < h₁ := by linarith
  have hx_pos : 0 < x := by linarith
  let t : ℝ := (h₁ - 1) / h₁
  have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hh₁.le) hh₁_pos.le, ?_⟩
    rw [div_lt_one hh₁_pos]
    linarith
  have h1t : 1 - t = h₁⁻¹ := by
    dsimp only [t]
    field_simp [hh₁_pos.ne']
    ring
  have hlow := rpow_sub_one_le_furuichi_lower hν ht_mem
  have hconst_pos : 0 < 1 - (ν * (1 - ν) / 2) * t ^ 2 := by
    have hq' : ν * (1 - ν) / 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (ν - 1 / 2)]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht_mem.1, ht_mem.2]
    have hprod : ν * (1 - ν) / 2 * t ^ 2 ≤ 1 / 8 :=
      (mul_le_mul hq' ht2 (sq_nonneg _) (by norm_num)).trans_eq (mul_one _)
    linarith
  have hpow_pos : 0 < (1 - t) ^ (1 - ν) := Real.rpow_pos_of_pos (by linarith [ht_mem.2]) _
  have hend_h₁ :
      (1 - (ν * (1 - ν) / 2) * t ^ 2)⁻¹ ≤ ((1 - ν) + ν * h₁) * h₁ ^ (-ν) := by
    have hdiv := div_le_div_of_nonneg_right hlow (mul_pos hpow_pos hconst_pos).le
    have hlhs : (1 - t) ^ (1 - ν) / ((1 - t) ^ (1 - ν) * (1 - (ν * (1 - ν) / 2) * t ^ 2)) =
        (1 - (ν * (1 - ν) / 2) * t ^ 2)⁻¹ := by
      field_simp [hpow_pos.ne', hconst_pos.ne']
    have hrhs_pow : h₁ * h₁ ^ (-ν) = h₁ ^ (1 - ν) := by
      calc
        h₁ * h₁ ^ (-ν) = h₁ ^ (1 : ℝ) * h₁ ^ (-ν) := by rw [Real.rpow_one]
        _ = h₁ ^ (1 - ν) := by rw [← Real.rpow_add hh₁_pos, sub_eq_add_neg]
    have h1t_pow : (1 - t) ^ (1 - ν) = (h₁ ^ (1 - ν))⁻¹ := by
      rw [h1t, Real.inv_rpow hh₁_pos.le]
    have hnum : 1 - (1 - ν) * t = ((1 - ν) + ν * h₁) / h₁ := by
      dsimp only [t]
      field_simp [hh₁_pos.ne']
      ring
    have hrhs : (1 - (1 - ν) * t) * (1 - (ν * (1 - ν) / 2) * t ^ 2) /
          ((1 - t) ^ (1 - ν) * (1 - (ν * (1 - ν) / 2) * t ^ 2)) =
        ((1 - ν) + ν * h₁) * h₁ ^ (-ν) := by
      rw [h1t_pow, hnum, mul_div_mul_right _ _ hconst_pos.ne', div_inv_eq_mul,
        div_mul_eq_mul_div, ← hrhs_pow]
      field_simp [hh₁_pos.ne']
    rwa [hlhs, hrhs] at hdiv
  have hmono := furuichi_ratio_monotoneOn hν (Set.mem_Ici.mpr hh₁.le)
    (Set.mem_Ici.mpr (hh₁.le.trans hx)) hx
  have hchain : (1 - (ν * (1 - ν) / 2) * t ^ 2)⁻¹ ≤ ((1 - ν) + ν * x) * x ^ (-ν) :=
    hend_h₁.trans hmono
  have hxν_pos : 0 < x ^ ν := Real.rpow_pos_of_pos hx_pos ν
  have hmul := mul_le_mul_of_nonneg_right hchain hxν_pos.le
  rwa [mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul

private lemma furuichi_upper_ge_one_endpoint {ν u : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) :
    1 + ν * u ≤ (1 + (ν * (1 - ν) / 2) * u ^ 2) * (1 + u) ^ ν := by
  set c : ℝ := ν * (1 - ν) / 2
  set F : ℝ → ℝ := fun s ↦ (1 + c * s ^ 2) * (1 + s) ^ ν - (1 + ν * s)
  let F' : ℝ → ℝ := fun s ↦
    (2 * c * s) * (1 + s) ^ ν + (1 + c * s ^ 2) * (ν * (1 + s) ^ (ν - 1)) - ν
  have hmono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := F') (convex_Ici 0) ?_ ?_ ?_
    · refine ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))).mul
        ?_).sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      exact (continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
        Or.inl (by dsimp; linarith [Set.mem_Ici.mp hs])
    · intro s hs
      rw [interior_Ici] at hs
      have h1s_ne : 1 + s ≠ 0 := by linarith [Set.mem_Ioi.mp hs]
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (1 * s + s * 1) s := by
        simpa only [← sq] using (hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)
      have hA : HasDerivAt (fun y : ℝ ↦ 1 + c * y ^ 2) (0 + (0 * s ^ 2 + c * (1 * s + s * 1))) s :=
        (hasDerivAt_const s 1).fun_add ((hasDerivAt_const s c).fun_mul hsq)
      have hB : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ ν)
          ((0 + 1) * ν * (1 + s) ^ (ν - 1)) s :=
        ((hasDerivAt_const s 1).fun_add (hasDerivAt_id' s)).rpow_const (Or.inl h1s_ne)
      have hC : HasDerivAt (fun y : ℝ ↦ 1 + ν * y) (0 + (0 * s + ν * 1)) s :=
        (hasDerivAt_const s 1).fun_add ((hasDerivAt_const s ν).fun_mul (hasDerivAt_id' s))
      convert ((hA.fun_mul hB).fun_sub hC).hasDerivWithinAt using 1
      dsimp only [F']
      ring
    · intro s hs
      rw [interior_Ici] at hs
      have hs_pos : 0 < s := Set.mem_Ioi.mp hs
      have h1s_pos : 0 < 1 + s := by linarith
      have h1ν : 1 - ν ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hν.2, sub_le_self 1 hν.1⟩
      have hbern : (1 + s) ^ (1 - ν) ≤ 1 + (1 - ν) * s :=
        rpow_one_add_le_one_add_mul_self (s := s) (by linarith) h1ν.1 h1ν.2
      have hpow1 : (1 + s) ^ ν = (1 + s) ^ (ν - 1) * (1 + s) := by
        rw [← Real.rpow_add_one h1s_pos.ne']
        ring_nf
      have hpow2 : (1 + s) ^ (ν - 1) * (1 + s) ^ (1 - ν) = 1 := by
        rw [← Real.rpow_add h1s_pos]
        simp
      have hid : F' s = ν * (1 + s) ^ (ν - 1) *
          ((1 - ν) * s * (1 + s) + (1 + c * s ^ 2) - (1 + s) ^ (1 - ν)) := by
        dsimp only [F', c]
        calc
          2 * (ν * (1 - ν) / 2) * s * (1 + s) ^ ν +
              (1 + ν * (1 - ν) / 2 * s ^ 2) * (ν * (1 + s) ^ (ν - 1)) - ν
              = ν * (1 + s) ^ (ν - 1) *
                  ((1 - ν) * s * (1 + s) + (1 + ν * (1 - ν) / 2 * s ^ 2)) -
                  ν * ((1 + s) ^ (ν - 1) * (1 + s) ^ (1 - ν)) := by
                rw [hpow1, hpow2]
                ring
          _ = ν * (1 + s) ^ (ν - 1) *
                ((1 - ν) * s * (1 + s) + (1 + ν * (1 - ν) / 2 * s ^ 2) -
                  (1 + s) ^ (1 - ν)) := by
                ring
      rw [hid]
      have hpos1 : 0 ≤ ν * (1 + s) ^ (ν - 1) :=
        mul_nonneg hν.1 (Real.rpow_nonneg h1s_pos.le _)
      have hpos2 : 0 ≤ (1 - ν) * s * (1 + s) + (1 + c * s ^ 2) - (1 + s) ^ (1 - ν) := by
        have hc_nn : 0 ≤ c :=
          div_nonneg (mul_nonneg hν.1 (sub_nonneg.mpr hν.2)) (by norm_num)
        nlinarith [h1ν.1, sq_nonneg s]
      exact mul_nonneg hpos1 hpos2
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at hle
  exact sub_nonneg.mp hle

private lemma furuichi_upper_ge_one {ν h₂ x : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (hx1 : 1 ≤ x) (hx2 : x ≤ h₂) :
    (1 - ν) + ν * x ≤ (1 + (ν * (1 - ν) / 2) * (h₂ - 1) ^ 2) * x ^ ν := by
  have hh₂_ge : 1 ≤ h₂ := hx1.trans hx2
  have hh₂_pos : 0 < h₂ := by linarith
  have hx_pos : 0 < x := by linarith
  have hmono := furuichi_ratio_monotoneOn hν (Set.mem_Ici.mpr hx1) (Set.mem_Ici.mpr hh₂_ge) hx2
  have hend := furuichi_upper_ge_one_endpoint hν (sub_nonneg.mpr hh₂_ge)
  rw [show (1 : ℝ) + (h₂ - 1) = h₂ by ring,
    show (1 : ℝ) + ν * (h₂ - 1) = (1 - ν) + ν * h₂ by ring] at hend
  have hend_ratio : ((1 - ν) + ν * h₂) * h₂ ^ (-ν) ≤ 1 + (ν * (1 - ν) / 2) * (h₂ - 1) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hend (Real.rpow_nonneg hh₂_pos.le (-ν))
    rwa [mul_assoc, ← Real.rpow_add hh₂_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
  have hchain : ((1 - ν) + ν * x) * x ^ (-ν) ≤ 1 + (ν * (1 - ν) / 2) * (h₂ - 1) ^ 2 :=
    hmono.trans hend_ratio
  have hmul := mul_le_mul_of_nonneg_right hchain (Real.rpow_nonneg hx_pos.le ν)
  rwa [mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul

private lemma furuichi_lower_scalar_unit {ν h₁ r₁ x : ℝ}
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) (hh₁ : 1 < h₁) (hr₁ : r₁ ∈ Set.Ico (-1 : ℝ) 0)
    (hx : h₁ ≤ x ∨ (0 < x ∧ x ≤ h₁⁻¹)) :
    CStarAlgebra.expR r₁ ((ν * (1 - ν) / 2) * ((h₁ - 1) / h₁) ^ 2) * x ^ ν ≤
      (1 - ν) + ν * x := by
  have hh₁_pos : 0 < h₁ := by linarith
  let α : ℝ := (ν * (1 - ν) / 2) * ((h₁ - 1) / h₁) ^ 2
  have hα_mem : α ∈ Set.Ico (0 : ℝ) 1 := by
    have h1 : 0 ≤ (h₁ - 1) / h₁ := div_nonneg (sub_nonneg.mpr hh₁.le) hh₁_pos.le
    have h2 : (h₁ - 1) / h₁ < 1 := (div_lt_one hh₁_pos).mpr (by linarith)
    have hq : ν * (1 - ν) / 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (ν - 1 / 2)]
    have hsq : ((h₁ - 1) / h₁) ^ 2 ≤ 1 := by nlinarith
    have hprod : α ≤ 1 / 8 := by
      calc
        α = (ν * (1 - ν) / 2) * ((h₁ - 1) / h₁) ^ 2 := rfl
        _ ≤ (1 / 8 : ℝ) * 1 := mul_le_mul hq hsq (sq_nonneg _) (by norm_num)
        _ = 1 / 8 := mul_one _
    exact ⟨by positivity [hν.1, sub_nonneg.mpr hν.2], by linarith⟩
  have hexp : CStarAlgebra.expR r₁ α ≤ (1 - α)⁻¹ :=
    CStarAlgebra.expR_le_expR_neg_one hr₁ hα_mem
  rcases hx with hx_ge | ⟨hx_pos, hx_le⟩
  · have hx_pos : 0 < x := by linarith
    have hstep := furuichi_lower_ge_one hν hh₁ hx_ge
    exact (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hx_pos.le ν)).trans hstep
  · have hxinv_ge : h₁ ≤ x⁻¹ := (le_inv_comm₀ hx_pos hh₁_pos).mp hx_le
    have h1ν : 1 - ν ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hν.2, sub_le_self 1 hν.1⟩
    have hstep := furuichi_lower_ge_one h1ν hh₁ hxinv_ge
    rw [show (1 - ν) * (1 - (1 - ν)) = ν * (1 - ν) by ring] at hstep
    have hbase := (mul_le_mul_of_nonneg_right hexp
      (Real.rpow_nonneg (inv_pos.mpr hx_pos).le _)).trans hstep
    have hmul := mul_le_mul_of_nonneg_right hbase hx_pos.le
    have hlhs : CStarAlgebra.expR r₁ α * (x⁻¹) ^ (1 - ν) * x = CStarAlgebra.expR r₁ α * x ^ ν := by
      rw [Real.inv_rpow hx_pos.le, Real.rpow_sub hx_pos, Real.rpow_one]
      have hxν_ne : x ^ ν ≠ 0 := (Real.rpow_pos_of_pos hx_pos ν).ne'
      field_simp [hx_pos.ne', hxν_ne]
    have hrhs : (1 - (1 - ν) + (1 - ν) * x⁻¹) * x = (1 - ν) + ν * x := by
      field_simp [hx_pos.ne']
      ring
    rwa [hlhs, hrhs] at hmul

private lemma furuichi_upper_scalar_unit {ν h₂ r₂ x : ℝ}
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) (hh₂ : 1 ≤ h₂) (hr₂ : r₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hx : (1 ≤ x ∧ x ≤ h₂) ∨ (h₂⁻¹ ≤ x ∧ x ≤ 1)) :
    (1 - ν) + ν * x ≤
      CStarAlgebra.expR r₂ ((ν * (1 - ν) / 2) * (h₂ - 1) ^ 2) * x ^ ν := by
  let β : ℝ := (ν * (1 - ν) / 2) * (h₂ - 1) ^ 2
  have hβ_nn : 0 ≤ β := by positivity [hν.1, sub_nonneg.mpr hν.2]
  have hexp : 1 + β ≤ CStarAlgebra.expR r₂ β := CStarAlgebra.one_add_le_expR hr₂ hβ_nn
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · have hx_pos : 0 < x := by linarith
    have hstep := furuichi_upper_ge_one hν hx1 hx2
    exact hstep.trans (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hx_pos.le ν))
  · have hh₂_pos : 0 < h₂ := by linarith
    have hx_pos : 0 < x := lt_of_lt_of_le (inv_pos.mpr hh₂_pos) hx1
    have hxinv1 : 1 ≤ x⁻¹ := (one_le_inv₀ hx_pos).mpr hx2
    have hxinv2 : x⁻¹ ≤ h₂ := (inv_le_comm₀ hh₂_pos hx_pos).mp hx1
    have h1ν : 1 - ν ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hν.2, sub_le_self 1 hν.1⟩
    have hstep := furuichi_upper_ge_one h1ν hxinv1 hxinv2
    rw [show (1 - ν) * (1 - (1 - ν)) = ν * (1 - ν) by ring] at hstep
    have hbase := hstep.trans
      (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (inv_pos.mpr hx_pos).le _))
    have hmul := mul_le_mul_of_nonneg_right hbase hx_pos.le
    have hlhs : (1 - (1 - ν) + (1 - ν) * x⁻¹) * x = (1 - ν) + ν * x := by
      field_simp [hx_pos.ne']
      ring
    have hrhs : CStarAlgebra.expR r₂ β * (x⁻¹) ^ (1 - ν) * x = CStarAlgebra.expR r₂ β * x ^ ν := by
      rw [Real.inv_rpow hx_pos.le, Real.rpow_sub hx_pos, Real.rpow_one]
      have hxν_ne : x ^ ν ≠ 0 := (Real.rpow_pos_of_pos hx_pos ν).ne'
      field_simp [hx_pos.ne', hxν_ne]
    rwa [hlhs, hrhs] at hmul

end ScalarFuruichi

/-- **Scalar Furuichi Kantorovich-type lower refinement** of Young's inequality: for separated
positive reals `0 < m' < M'` and `σ, τ` with `0 < σ ≤ m' < M' ≤ τ` (or `σ` and `τ` swapped),
`ν ∈ [0, 1]`, and `r₁ ∈ [-1, 0)`,
`expR r₁ ((ν * (1 - ν) / 2) * ((M' / m' - 1) / (M' / m')) ^ 2) * (σ ^ (1 - ν) * τ ^ ν) ≤`
`(1 - ν) * σ + ν * τ`. -/
theorem weightedGeomMean_le_weightedArithMean_furuichi
    {m' M' σ τ ν r₁ : ℝ}
    (hm' : 0 < m') (hm'M' : m' < M')
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) (hr₁ : r₁ ∈ Set.Ico (-1 : ℝ) 0)
    (hστ : (0 < σ ∧ σ ≤ m' ∧ M' ≤ τ) ∨ (0 < τ ∧ τ ≤ m' ∧ M' ≤ σ)) :
    CStarAlgebra.expR r₁ ((ν * (1 - ν) / 2) * ((M' / m' - 1) / (M' / m')) ^ 2) *
      (σ ^ (1 - ν) * τ ^ ν) ≤ (1 - ν) * σ + ν * τ := by
  have hh₁ : 1 < M' / m' := (one_lt_div hm').mpr hm'M'
  have hcase : ∀ {a b μ : ℝ}, μ ∈ Set.Icc (0 : ℝ) 1 →
      0 < a → a ≤ m' → M' ≤ b →
      CStarAlgebra.expR r₁ ((μ * (1 - μ) / 2) * ((M' / m' - 1) / (M' / m')) ^ 2) *
        (a ^ (1 - μ) * b ^ μ) ≤ (1 - μ) * a + μ * b := by
    intro a b μ hμ ha_pos ham' hM'b
    have hx_ge : M' / m' ≤ b / a := div_le_div₀ (by linarith) hM'b ha_pos ham'
    have hunit := furuichi_lower_scalar_unit hμ hh₁ hr₁ (Or.inl hx_ge)
    have hmul := mul_le_mul_of_nonneg_right hunit ha_pos.le
    have hlhs : CStarAlgebra.expR r₁ ((μ * (1 - μ) / 2) * ((M' / m' - 1) / (M' / m')) ^ 2) *
          (b / a) ^ μ * a =
        CStarAlgebra.expR r₁ ((μ * (1 - μ) / 2) * ((M' / m' - 1) / (M' / m')) ^ 2) *
          (a ^ (1 - μ) * b ^ μ) := by
      have hb_pos : 0 < b := hm'.trans_le (hm'M'.le.trans hM'b)
      rw [Real.div_rpow hb_pos.le ha_pos.le, Real.rpow_sub ha_pos, Real.rpow_one]
      have haμ_ne : a ^ μ ≠ 0 := (Real.rpow_pos_of_pos ha_pos μ).ne'
      field_simp [ha_pos.ne', haμ_ne]
    have hrhs : ((1 - μ) + μ * (b / a)) * a = (1 - μ) * a + μ * b := by
      field_simp [ha_pos.ne']
    rwa [hlhs, hrhs] at hmul
  rcases hστ with ⟨hσ_pos, hσm', hM'τ⟩ | ⟨hτ_pos, hτm', hM'σ⟩
  · exact hcase hν hσ_pos hσm' hM'τ
  · have h1ν : 1 - ν ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hν.2, sub_le_self 1 hν.1⟩
    have hres := hcase h1ν hτ_pos hτm' hM'σ
    rw [show (1 - ν) * (1 - (1 - ν)) = ν * (1 - ν) by ring,
      show 1 - (1 - ν) = ν by ring, mul_comm (τ ^ ν) (σ ^ (1 - ν)),
      add_comm (ν * τ) ((1 - ν) * σ)] at hres
    exact hres

/-- **Scalar Furuichi Kantorovich-type upper refinement** of Young's inequality: for separated
positive reals `0 < m ≤ m' < M' ≤ M`, `σ, τ` lying in `[m, m']` and `[M', M]` (in either order),
`ν ∈ [0, 1]`, and `r₂ ∈ (0, 1]`,
`(1 - ν) * σ + ν * τ ≤ expR r₂ ((ν * (1 - ν) / 2) * (M / m - 1) ^ 2) * (σ ^ (1 - ν) * τ ^ ν)`. -/
theorem weightedArithMean_le_weightedGeomMean_furuichi
    {m m' M' M σ τ ν r₂ : ℝ}
    (hm : 0 < m) (hmm' : m ≤ m') (hm'M' : m' < M') (hM'M : M' ≤ M)
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) (hr₂ : r₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hστ : (m ≤ σ ∧ σ ≤ m' ∧ M' ≤ τ ∧ τ ≤ M) ∨
           (m ≤ τ ∧ τ ≤ m' ∧ M' ≤ σ ∧ σ ≤ M)) :
    (1 - ν) * σ + ν * τ ≤
      CStarAlgebra.expR r₂ ((ν * (1 - ν) / 2) * (M / m - 1) ^ 2) *
        (σ ^ (1 - ν) * τ ^ ν) := by
  have hm'_pos : 0 < m' := hm.trans_le hmm'
  have hh₂ : 1 ≤ M / m := (one_le_div hm).mpr (hmm'.trans (hm'M'.le.trans hM'M))
  have hcase : ∀ {a b μ : ℝ}, μ ∈ Set.Icc (0 : ℝ) 1 →
      m ≤ a → a ≤ m' → M' ≤ b → b ≤ M →
      (1 - μ) * a + μ * b ≤
        CStarAlgebra.expR r₂ ((μ * (1 - μ) / 2) * (M / m - 1) ^ 2) *
          (a ^ (1 - μ) * b ^ μ) := by
    intro a b μ hμ hma ham' hM'b hbM
    have ha_pos : 0 < a := hm.trans_le hma
    have hb_pos : 0 < b := hm'_pos.trans_le (hm'M'.le.trans hM'b)
    have hx1 : 1 ≤ b / a := (one_le_div ha_pos).mpr (ham'.trans (hm'M'.le.trans hM'b))
    have hx2 : b / a ≤ M / m := div_le_div₀ (by linarith) hbM hm hma
    have hunit := furuichi_upper_scalar_unit hμ hh₂ hr₂ (Or.inl ⟨hx1, hx2⟩)
    have hmul := mul_le_mul_of_nonneg_right hunit ha_pos.le
    have hlhs : ((1 - μ) + μ * (b / a)) * a = (1 - μ) * a + μ * b := by
      field_simp [ha_pos.ne']
    have hrhs : CStarAlgebra.expR r₂ ((μ * (1 - μ) / 2) * (M / m - 1) ^ 2) *
          (b / a) ^ μ * a =
        CStarAlgebra.expR r₂ ((μ * (1 - μ) / 2) * (M / m - 1) ^ 2) *
          (a ^ (1 - μ) * b ^ μ) := by
      rw [Real.div_rpow hb_pos.le ha_pos.le, Real.rpow_sub ha_pos, Real.rpow_one]
      have haμ_ne : a ^ μ ≠ 0 := (Real.rpow_pos_of_pos ha_pos μ).ne'
      field_simp [ha_pos.ne', haμ_ne]
    rwa [hlhs, hrhs] at hmul
  rcases hστ with ⟨hmσ, hσm', hM'τ, hτM⟩ | ⟨hmτ, hτm', hM'σ, hσM⟩
  · exact hcase hν hmσ hσm' hM'τ hτM
  · have h1ν : 1 - ν ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hν.2, sub_le_self 1 hν.1⟩
    have hres := hcase h1ν hmτ hτm' hM'σ hσM
    rw [show (1 - ν) * (1 - (1 - ν)) = ν * (1 - ν) by ring,
      show 1 - (1 - ν) = ν by ring, mul_comm (τ ^ ν) (σ ^ (1 - ν)),
      add_comm (ν * τ) ((1 - ν) * σ)] at hres
    exact hres

/-- Midpoint (`ν = 1 / 2`, `r₁ = -1`) scalar Furuichi Kantorovich-type refinement: for
`0 < σ ≤ m' < M' ≤ τ`,
`(1 - 1 / 8 * (1 - 1 / (M' / m')) ^ 2)⁻¹ * √(σ * τ) ≤ (σ + τ) / 2`. -/
theorem sqrt_mul_le_arithMean_furuichi {m' M' σ τ : ℝ}
    (hσ : 0 < σ) (hσm' : σ ≤ m') (hm'M' : m' < M') (hM'τ : M' ≤ τ) :
    (1 - 1 / 8 * (1 - 1 / (M' / m')) ^ 2)⁻¹ * √(σ * τ) ≤ (σ + τ) / 2 := by
  have hm'_pos : 0 < m' := hσ.trans_le hσm'
  have hbase := weightedGeomMean_le_weightedArithMean_furuichi
    (m' := m') (M' := M') (σ := σ) (τ := τ) (ν := 1 / 2) (r₁ := -1)
    hm'_pos hm'M' ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩
    (Or.inl ⟨hσ, hσm', hM'τ⟩)
  rw [CStarAlgebra.expR_neg_one] at hbase
  have hratio_ne : M' / m' ≠ 0 := (div_pos (hm'_pos.trans hm'M') hm'_pos).ne'
  have hsub : (M' / m' - 1) / (M' / m') = 1 - 1 / (M' / m') := by
    rw [sub_div, div_self hratio_ne]
  have hcoeff : ((1 / 2 : ℝ) * (1 - 1 / 2) / 2) * ((M' / m' - 1) / (M' / m')) ^ 2 =
      1 / 8 * (1 - 1 / (M' / m')) ^ 2 := by
    rw [hsub]
    ring
  have hgeom : σ ^ (1 - (1 / 2 : ℝ)) * τ ^ (1 / 2 : ℝ) = √(σ * τ) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul hσ.le]
  have harith : (1 - (1 / 2 : ℝ)) * σ + (1 / 2 : ℝ) * τ = (σ + τ) / 2 := by ring
  rwa [hcoeff, hgeom, harith] at hbase

end Real

namespace CStarAlgebra

section OperatorFuruichi

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma isStrictlyPositive_algebraMap_of_pos {c : ℝ} (hc : 0 < c) :
    IsStrictlyPositive (algebraMap ℝ A c) := by
  refine ⟨?_, ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg hc.le zero_le_one
  · refine isUnit_iff_exists.mpr ⟨algebraMap ℝ A c⁻¹, ?_, ?_⟩
    · rw [← map_mul, mul_inv_cancel₀ hc.ne', map_one]
    · rw [← map_mul, inv_mul_cancel₀ hc.ne', map_one]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma ringInverse_algebraMap {c : ℝ} (hc : c ≠ 0) :
    (algebraMap ℝ A c)⁻¹ʳ = algebraMap ℝ A c⁻¹ := by
  let u : Aˣ := ⟨algebraMap ℝ A c, algebraMap ℝ A c⁻¹,
    by rw [← map_mul, mul_inv_cancel₀ hc, map_one],
    by rw [← map_mul, inv_mul_cancel₀ hc, map_one]⟩
  exact Ring.inverse_unit u

private lemma conjSqrt_ringInverse_algebraMap {T : A} (hT : IsStrictlyPositive T) (c : ℝ) :
    CFC.conjSqrt T⁻¹ʳ (algebraMap ℝ A c) = c • T⁻¹ʳ := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, CFC.conjSqrt_one _ hT.ringInverse.nonneg]

private lemma spectrum_conjSqrt_ringInverse_caseOne {m m' M' M : ℝ}
    (hm : 0 < m) (hm'M' : m' < M') (hmm' : m ≤ m') (hM'M : M' ≤ M)
    {T S : A} (hT : IsStrictlyPositive T) (hS : IsStrictlyPositive S)
    (hmT : algebraMap ℝ A m ≤ T) (hTm' : T ≤ algebraMap ℝ A m')
    (hM'S : algebraMap ℝ A M' ≤ S) (hSM : S ≤ algebraMap ℝ A M) :
    ∀ x ∈ spectrum ℝ (CFC.conjSqrt T⁻¹ʳ S), x ∈ Set.Icc (M' / m') (M / m) := by
  have hm'_pos : 0 < m' := hm.trans_le hmm'
  have hM'_pos : 0 < M' := hm'_pos.trans hm'M'
  have hM_pos : 0 < M := hM'_pos.trans_le hM'M
  set X : A := CFC.conjSqrt T⁻¹ʳ S
  have hX_sa : IsSelfAdjoint X := (TauCeti.conjSqrt_nonneg T⁻¹ʳ hS.nonneg).isSelfAdjoint
  intro x hx
  refine ⟨?_, ?_⟩
  · have h1 : (algebraMap ℝ A m')⁻¹ʳ ≤ T⁻¹ʳ :=
      CStarAlgebra.ringInverse_le_ringInverse hTm' hT
    rw [ringInverse_algebraMap hm'_pos.ne'] at h1
    have h2 : M' • algebraMap ℝ A m'⁻¹ ≤ M' • T⁻¹ʳ :=
      smul_le_smul_of_nonneg_left h1 hM'_pos.le
    have h3 : M' • T⁻¹ʳ ≤ X := by
      rw [← conjSqrt_ringInverse_algebraMap hT M']
      exact CFC.conjSqrt_le_conjSqrt hM'S
    have hlo : algebraMap ℝ A (M' / m') ≤ X := by
      have hmap : algebraMap ℝ A (M' / m') = M' • algebraMap ℝ A m'⁻¹ := by
        rw [div_eq_mul_inv, map_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact hmap ▸ h2.trans h3
    exact (algebraMap_le_iff_le_spectrum hX_sa).mp hlo x hx
  · have h1 : T⁻¹ʳ ≤ (algebraMap ℝ A m)⁻¹ʳ :=
      CStarAlgebra.ringInverse_le_ringInverse hmT (isStrictlyPositive_algebraMap_of_pos hm)
    rw [ringInverse_algebraMap hm.ne'] at h1
    have h2 : M • T⁻¹ʳ ≤ M • algebraMap ℝ A m⁻¹ :=
      smul_le_smul_of_nonneg_left h1 hM_pos.le
    have h3 : X ≤ M • T⁻¹ʳ := by
      rw [← conjSqrt_ringInverse_algebraMap hT M]
      exact CFC.conjSqrt_le_conjSqrt hSM
    have hhi : X ≤ algebraMap ℝ A (M / m) := by
      have hmap : algebraMap ℝ A (M / m) = M • algebraMap ℝ A m⁻¹ := by
        rw [div_eq_mul_inv, map_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact h3.trans (h2.trans_eq hmap.symm)
    exact (le_algebraMap_iff_spectrum_le hX_sa).mp hhi x hx

private lemma spectrum_conjSqrt_ringInverse_subset {m m' M' M : ℝ}
    (hm : 0 < m) (hm'M' : m' < M') (hmm' : m ≤ m') (hM'M : M' ≤ M)
    {T S : A} (hT : IsStrictlyPositive T) (hS : IsStrictlyPositive S)
    (hTS : (algebraMap ℝ A m ≤ T ∧ T ≤ algebraMap ℝ A m' ∧
            algebraMap ℝ A M' ≤ S ∧ S ≤ algebraMap ℝ A M) ∨
           (algebraMap ℝ A m ≤ S ∧ S ≤ algebraMap ℝ A m' ∧
            algebraMap ℝ A M' ≤ T ∧ T ≤ algebraMap ℝ A M)) :
    ∀ x ∈ spectrum ℝ (CFC.conjSqrt T⁻¹ʳ S),
      x ∈ Set.Icc (M' / m') (M / m) ∨ x ∈ Set.Icc (m / M) (m' / M') := by
  have hm'_pos : 0 < m' := hm.trans_le hmm'
  have hM'_pos : 0 < M' := hm'_pos.trans hm'M'
  have hM_pos : 0 < M := hM'_pos.trans_le hM'M
  set X : A := CFC.conjSqrt T⁻¹ʳ S
  have hX_sa : IsSelfAdjoint X := (TauCeti.conjSqrt_nonneg T⁻¹ʳ hS.nonneg).isSelfAdjoint
  intro x hx
  rcases hTS with ⟨hmT, hTm', hM'S, hSM⟩ | ⟨hmS, hSm', hM'T, hTM⟩
  · exact Or.inl (spectrum_conjSqrt_ringInverse_caseOne hm hm'M' hmm' hM'M hT hS
      hmT hTm' hM'S hSM x hx)
  · refine Or.inr ⟨?_, ?_⟩
    · have h1 : (algebraMap ℝ A M)⁻¹ʳ ≤ T⁻¹ʳ :=
        CStarAlgebra.ringInverse_le_ringInverse hTM hT
      rw [ringInverse_algebraMap hM_pos.ne'] at h1
      have h2 : m • algebraMap ℝ A M⁻¹ ≤ m • T⁻¹ʳ :=
        smul_le_smul_of_nonneg_left h1 hm.le
      have h3 : m • T⁻¹ʳ ≤ X := by
        rw [← conjSqrt_ringInverse_algebraMap hT m]
        exact CFC.conjSqrt_le_conjSqrt hmS
      have hlo : algebraMap ℝ A (m / M) ≤ X := by
        have hmap : algebraMap ℝ A (m / M) = m • algebraMap ℝ A M⁻¹ := by
          rw [div_eq_mul_inv, map_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact hmap ▸ h2.trans h3
      exact (algebraMap_le_iff_le_spectrum hX_sa).mp hlo x hx
    · have h1 : T⁻¹ʳ ≤ (algebraMap ℝ A M')⁻¹ʳ :=
        CStarAlgebra.ringInverse_le_ringInverse hM'T (isStrictlyPositive_algebraMap_of_pos hM'_pos)
      rw [ringInverse_algebraMap hM'_pos.ne'] at h1
      have h2 : m' • T⁻¹ʳ ≤ m' • algebraMap ℝ A M'⁻¹ :=
        smul_le_smul_of_nonneg_left h1 hm'_pos.le
      have h3 : X ≤ m' • T⁻¹ʳ := by
        rw [← conjSqrt_ringInverse_algebraMap hT m']
        exact CFC.conjSqrt_le_conjSqrt hSm'
      have hhi : X ≤ algebraMap ℝ A (m' / M') := by
        have hmap : algebraMap ℝ A (m' / M') = m' • algebraMap ℝ A M'⁻¹ := by
          rw [div_eq_mul_inv, map_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact h3.trans (h2.trans_eq hmap.symm)
      exact (le_algebraMap_iff_spectrum_le hX_sa).mp hhi x hx

private lemma conjSqrt_weightedArithMean {T S : A} (hT : IsStrictlyPositive T) (ν : ℝ) :
    CFC.conjSqrt T ((1 - ν) • (1 : A) + ν • CFC.conjSqrt T⁻¹ʳ S) = weightedArithMean ν T S := by
  rw [map_add, map_smul, map_smul, CFC.conjSqrt_one T hT.nonneg,
    CFC.conjSqrt_conjSqrt_ringInverse T S hT, weightedArithMean_def]

/-- **Operator Furuichi Kantorovich-type lower refinement** of Young's inequality: for strictly
positive `T, S` separated by `m ≤ T ≤ m' < M' ≤ S ≤ M` (or `T` and `S` swapped), `ν ∈ [0, 1]`,
and `r₁ ∈ [-1, 0)`,
`expR r₁ ((ν * (1 - ν) / 2) * ((M' / m' - 1) / (M' / m')) ^ 2) • weightedGeomMean ν T S ≤`
`weightedArithMean ν T S`. -/
theorem expR_smul_weightedGeomMean_le_weightedArithMean
    {m m' M' M : ℝ} (hm : 0 < m) (hmm' : m ≤ m') (hm'M' : m' < M') (hM'M : M' ≤ M)
    {T S : A} (hT : IsStrictlyPositive T) (hS : IsStrictlyPositive S)
    {ν r₁ : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) (hr₁ : r₁ ∈ Set.Ico (-1 : ℝ) 0)
    (hTS : (algebraMap ℝ A m ≤ T ∧ T ≤ algebraMap ℝ A m' ∧
            algebraMap ℝ A M' ≤ S ∧ S ≤ algebraMap ℝ A M) ∨
           (algebraMap ℝ A m ≤ S ∧ S ≤ algebraMap ℝ A m' ∧
            algebraMap ℝ A M' ≤ T ∧ T ≤ algebraMap ℝ A M)) :
    expR r₁ ((ν * (1 - ν) / 2) * ((M' / m' - 1) / (M' / m')) ^ 2) • weightedGeomMean ν T S ≤
      weightedArithMean ν T S := by
  have hm'_pos : 0 < m' := hm.trans_le hmm'
  have hh₁ : 1 < M' / m' := (one_lt_div hm'_pos).mpr hm'M'
  set c₁ : ℝ := expR r₁ ((ν * (1 - ν) / 2) * ((M' / m' - 1) / (M' / m')) ^ 2)
  set X : A := CFC.conjSqrt T⁻¹ʳ S
  have hX_sp : IsStrictlyPositive X :=
    (CFC.isStrictlyPositive_conjSqrt_iff T⁻¹ʳ S hT.ringInverse).mpr hS
  have hspec := spectrum_conjSqrt_ringInverse_subset hm hm'M' hmm' hM'M hT hS hTS
  have hcontL : ContinuousOn (fun x : ℝ ↦ c₁ * x ^ ν) (spectrum ℝ X) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (hX_sp.spectrum_pos hx).ne')
  have hcontR : ContinuousOn (fun x : ℝ ↦ (1 - ν) + ν * x) (spectrum ℝ X) := by fun_prop
  have hX_le : c₁ • (X ^ ν) ≤ (1 - ν) • (1 : A) + ν • X := by
    rw [cfc_const_mul_rpow hX_sp c₁ ν, cfc_affine_eq hX_sp.nonneg.isSelfAdjoint (1 - ν) ν,
      cfc_le_iff _ _ X hcontL hcontR hX_sp.nonneg.isSelfAdjoint]
    intro x hx
    have hx_pos : 0 < x := hX_sp.spectrum_pos hx
    rcases hspec x hx with ⟨hx_lo, _⟩ | ⟨_, hx_hi⟩
    · exact Real.furuichi_lower_scalar_unit hν hh₁ hr₁ (Or.inl hx_lo)
    · exact Real.furuichi_lower_scalar_unit hν hh₁ hr₁
        (Or.inr ⟨hx_pos, by rwa [inv_div]⟩)
  calc
    c₁ • weightedGeomMean ν T S = CFC.conjSqrt T (c₁ • (X ^ ν)) := by
      rw [weightedGeomMean_def, map_smul]
    _ ≤ CFC.conjSqrt T ((1 - ν) • (1 : A) + ν • X) := CFC.conjSqrt_monotone hX_le
    _ = weightedArithMean ν T S := conjSqrt_weightedArithMean hT ν

/-- **Operator Furuichi Kantorovich-type upper refinement** of Young's inequality: for strictly
positive `T, S` separated by `m ≤ T ≤ m' < M' ≤ S ≤ M` (or `T` and `S` swapped), `ν ∈ [0, 1]`,
and `r₂ ∈ (0, 1]`,
`weightedArithMean ν T S ≤`
`expR r₂ ((ν * (1 - ν) / 2) * (M / m - 1) ^ 2) • weightedGeomMean ν T S`. -/
theorem weightedArithMean_le_expR_smul_weightedGeomMean
    {m m' M' M : ℝ} (hm : 0 < m) (hmm' : m ≤ m') (hm'M' : m' < M') (hM'M : M' ≤ M)
    {T S : A} (hT : IsStrictlyPositive T) (hS : IsStrictlyPositive S)
    {ν r₂ : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) (hr₂ : r₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hTS : (algebraMap ℝ A m ≤ T ∧ T ≤ algebraMap ℝ A m' ∧
            algebraMap ℝ A M' ≤ S ∧ S ≤ algebraMap ℝ A M) ∨
           (algebraMap ℝ A m ≤ S ∧ S ≤ algebraMap ℝ A m' ∧
            algebraMap ℝ A M' ≤ T ∧ T ≤ algebraMap ℝ A M)) :
    weightedArithMean ν T S ≤
      expR r₂ ((ν * (1 - ν) / 2) * (M / m - 1) ^ 2) • weightedGeomMean ν T S := by
  have hm'_pos : 0 < m' := hm.trans_le hmm'
  have hh₂ : 1 ≤ M / m := (one_le_div hm).mpr (hmm'.trans (hm'M'.le.trans hM'M))
  set c₂ : ℝ := expR r₂ ((ν * (1 - ν) / 2) * (M / m - 1) ^ 2)
  set X : A := CFC.conjSqrt T⁻¹ʳ S
  have hX_sp : IsStrictlyPositive X :=
    (CFC.isStrictlyPositive_conjSqrt_iff T⁻¹ʳ S hT.ringInverse).mpr hS
  have hspec := spectrum_conjSqrt_ringInverse_subset hm hm'M' hmm' hM'M hT hS hTS
  have hcontL : ContinuousOn (fun x : ℝ ↦ (1 - ν) + ν * x) (spectrum ℝ X) := by fun_prop
  have hcontR : ContinuousOn (fun x : ℝ ↦ c₂ * x ^ ν) (spectrum ℝ X) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (hX_sp.spectrum_pos hx).ne')
  have hX_le : (1 - ν) • (1 : A) + ν • X ≤ c₂ • (X ^ ν) := by
    rw [cfc_affine_eq hX_sp.nonneg.isSelfAdjoint (1 - ν) ν, cfc_const_mul_rpow hX_sp c₂ ν,
      cfc_le_iff _ _ X hcontL hcontR hX_sp.nonneg.isSelfAdjoint]
    intro x hx
    rcases hspec x hx with ⟨hx_lo, hx_hi⟩ | ⟨hx_lo, hx_hi⟩
    · have hh₁ : 1 ≤ M' / m' := (one_le_div hm'_pos).mpr hm'M'.le
      exact Real.furuichi_upper_scalar_unit hν hh₂ hr₂ (Or.inl ⟨hh₁.trans hx_lo, hx_hi⟩)
    · have hh₁_inv : m' / M' ≤ 1 :=
        (div_le_one (hm'_pos.trans hm'M')).mpr hm'M'.le
      exact Real.furuichi_upper_scalar_unit hν hh₂ hr₂
        (Or.inr ⟨by rwa [inv_div], hx_hi.trans hh₁_inv⟩)
  calc
    weightedArithMean ν T S = CFC.conjSqrt T ((1 - ν) • (1 : A) + ν • X) :=
      (conjSqrt_weightedArithMean hT ν).symm
    _ ≤ CFC.conjSqrt T (c₂ • (X ^ ν)) := CFC.conjSqrt_monotone hX_le
    _ = c₂ • weightedGeomMean ν T S := by
      rw [weightedGeomMean_def, map_smul]

end OperatorFuruichi

end CStarAlgebra

namespace ContinuousLinearMap

section FinTwoWitness

private lemma commute_of_furuichi_midpoint_eq {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [Nontrivial A] {T S : A}
    (hT : IsStrictlyPositive T) (hS : IsStrictlyPositive S)
    (hX_gt1 : ∀ x ∈ spectrum ℝ (CFC.conjSqrt T⁻¹ʳ S), 1 < x) {c : ℝ}
    (heq : c • CStarAlgebra.weightedGeomMean (1 / 2) T S =
      CStarAlgebra.weightedArithMean (1 / 2) T S) :
    T * S = S * T := by
  set X : A := CFC.conjSqrt T⁻¹ʳ S
  have hX_sp : IsStrictlyPositive X :=
    (CFC.isStrictlyPositive_conjSqrt_iff T⁻¹ʳ S hT.ringInverse).mpr hS
  have hX_sa : IsSelfAdjoint X := hX_sp.nonneg.isSelfAdjoint
  have hconj_eq :
      CFC.conjSqrt T (c • CFC.sqrt X) =
        CFC.conjSqrt T ((1 - (1 / 2 : ℝ)) • (1 : A) + (1 / 2 : ℝ) • X) := by
    calc
      CFC.conjSqrt T (c • CFC.sqrt X) = c • CStarAlgebra.weightedGeomMean (1 / 2) T S := by
        rw [map_smul, CStarAlgebra.weightedGeomMean_def, ← CFC.sqrt_eq_rpow]
      _ = CStarAlgebra.weightedArithMean (1 / 2) T S := heq
      _ = CFC.conjSqrt T ((1 - (1 / 2 : ℝ)) • (1 : A) + (1 / 2 : ℝ) • X) := by
        rw [map_add, map_smul, map_smul, CFC.conjSqrt_one T hT.nonneg,
          CFC.conjSqrt_conjSqrt_ringInverse T S hT, CStarAlgebra.weightedArithMean_def]
  have hX_eq : c • CFC.sqrt X = (1 / 2 : ℝ) • (1 : A) + (1 / 2 : ℝ) • X := by
    have hinv := congrArg (CFC.conjSqrt T⁻¹ʳ) hconj_eq
    rw [CFC.conjSqrt_ringInverse_conjSqrt T _ hT,
      CFC.conjSqrt_ringInverse_conjSqrt T _ hT] at hinv
    norm_num at hinv
    exact hinv
  have hcontL : ContinuousOn (fun x : ℝ ↦ c * √x) (spectrum ℝ X) :=
    continuousOn_const.mul Real.continuous_sqrt.continuousOn
  have hcontR : ContinuousOn (fun x : ℝ ↦ (1 + x) / 2) (spectrum ℝ X) := by fun_prop
  have hcfc_eq : cfc (fun x : ℝ ↦ c * √x) X = cfc (fun x : ℝ ↦ (1 + x) / 2) X := by
    have hlhs : c • CFC.sqrt X = cfc (fun x : ℝ ↦ c * √x) X := by
      rw [CFC.sqrt_eq_real_sqrt X hX_sp.nonneg, cfcₙ_eq_cfc,
        ← cfc_smul (R := ℝ) c Real.sqrt X Real.continuous_sqrt.continuousOn]
      rfl
    have hrhs : (1 / 2 : ℝ) • (1 : A) + (1 / 2 : ℝ) • X = cfc (fun x : ℝ ↦ (1 + x) / 2) X := by
      rw [CStarAlgebra.cfc_affine_eq hX_sa (1 / 2 : ℝ) (1 / 2 : ℝ)]
      congr 1
      ext x
      ring
    rwa [← hlhs, ← hrhs]
  have hspec_eq : ∀ x ∈ spectrum ℝ X, c * √x = (1 + x) / 2 := by
    have hle1 : cfc (fun x : ℝ ↦ c * √x) X ≤ cfc (fun x : ℝ ↦ (1 + x) / 2) X := hcfc_eq.le
    have hle2 : cfc (fun x : ℝ ↦ (1 + x) / 2) X ≤ cfc (fun x : ℝ ↦ c * √x) X := hcfc_eq.ge
    rw [cfc_le_iff _ _ X hcontL hcontR hX_sa] at hle1
    rw [cfc_le_iff _ _ X hcontR hcontL hX_sa] at hle2
    exact fun x hx ↦ le_antisymm (hle1 x hx) (hle2 x hx)
  obtain ⟨x₀, hx₀⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) X hX_sa
  have hconst_spec : ∀ x ∈ spectrum ℝ X, x = x₀ := by
    intro x hx
    have hx_gt1 := hX_gt1 x hx
    have hx₀_gt1 := hX_gt1 x₀ hx₀
    have hrx_gt1 : 1 < √x := Real.lt_sqrt_of_sq_lt (by linarith)
    have hrx₀_gt1 : 1 < √x₀ := Real.lt_sqrt_of_sq_lt (by linarith)
    have hqx : √x ^ 2 - 2 * c * √x + 1 = 0 := by
      have heqx := hspec_eq x hx
      rw [Real.sq_sqrt (by linarith)]
      linarith
    have hqx₀ : √x₀ ^ 2 - 2 * c * √x₀ + 1 = 0 := by
      have heqx₀ := hspec_eq x₀ hx₀
      rw [Real.sq_sqrt (by linarith)]
      linarith
    have hdiff : (√x - √x₀) * (√x + √x₀ - 2 * c) = 0 := by linarith
    have hsqrt_eq : √x = √x₀ := by
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exact sub_eq_zero.mp h0
      · exfalso
        have hprod1 : √x * √x₀ = 1 := by
          have hsum : √x + √x₀ = 2 * c := sub_eq_zero.mp h0
          nlinarith
        have hprod_gt1 : 1 < √x * √x₀ := one_lt_mul hrx_gt1.le hrx₀_gt1
        linarith
    calc
      x = √x ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ = √x₀ ^ 2 := by rw [hsqrt_eq]
      _ = x₀ := Real.sq_sqrt (by linarith)
  have hX_scalar : X = algebraMap ℝ A x₀ := by
    rw [← cfc_id ℝ X, cfc_congr (f := id) (g := fun _ ↦ x₀) hconst_spec, cfc_const x₀ X]
  have hS_eq : S = x₀ • T := by
    calc
      S = CFC.conjSqrt T X := (CFC.conjSqrt_conjSqrt_ringInverse T S hT).symm
      _ = CFC.conjSqrt T (x₀ • (1 : A)) := by
        rw [hX_scalar, Algebra.algebraMap_eq_smul_one]
      _ = x₀ • T := by
        rw [map_smul, CFC.conjSqrt_one T hT.nonneg]
  rw [hS_eq, mul_smul_comm, smul_mul_assoc]

private lemma spectral_interval_of_proj_comb
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {P : A} (hP0 : 0 ≤ P) (hP1 : P ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    algebraMap ℝ A a ≤ a • P + b • (1 - P) ∧
      a • P + b • (1 - P) ≤ algebraMap ℝ A b := by
  have h1P : 0 ≤ 1 - P := sub_nonneg.mpr hP1
  refine ⟨?_, ?_⟩
  · have hmap : algebraMap ℝ A a = a • P + a • (1 - P) := by
      rw [← smul_add, add_sub_cancel, Algebra.algebraMap_eq_smul_one]
    rw [hmap]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_right hab h1P)
  · have hmap : algebraMap ℝ A b = b • P + b • (1 - P) := by
      rw [← smul_add, add_sub_cancel, Algebra.algebraMap_eq_smul_one]
    rw [hmap]
    exact add_le_add (smul_le_smul_of_nonneg_right hab hP0) le_rfl

/-- Non-vacuity and strict separation witness on `EuclideanSpace ℂ (Fin 2)`: there exist
noncommuting strictly positive `2 × 2` operators `T, S` with separated spectral bounds
`0 < m ≤ T ≤ m' < M' ≤ S ≤ M` for which Furuichi's Kantorovich-type lower and upper bounds at
`ν = 1 / 2` are both strict and strictly improve upon the unrefined geometric mean. -/
theorem exists_furuichi_strict_finTwo :
    ∃ T S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ∃ m m' M' M : ℝ, 0 < m ∧ m ≤ m' ∧ m' < M' ∧ M' ≤ M ∧
        IsStrictlyPositive T ∧ IsStrictlyPositive S ∧
        T ∘L S ≠ S ∘L T ∧
        algebraMap ℝ _ m ≤ T ∧ T ≤ algebraMap ℝ _ m' ∧
        algebraMap ℝ _ M' ≤ S ∧ S ≤ algebraMap ℝ _ M ∧
        let ν : ℝ := 1 / 2
        let α : ℝ := (ν * (1 - ν) / 2) * ((M' / m' - 1) / (M' / m')) ^ 2
        let β : ℝ := (ν * (1 - ν) / 2) * (M / m - 1) ^ 2
        CStarAlgebra.weightedGeomMean ν T S <
          CStarAlgebra.expR (-1) α • CStarAlgebra.weightedGeomMean ν T S ∧
        CStarAlgebra.expR (-1) α • CStarAlgebra.weightedGeomMean ν T S <
          CStarAlgebra.weightedArithMean ν T S ∧
        CStarAlgebra.weightedArithMean ν T S <
          CStarAlgebra.expR 1 β • CStarAlgebra.weightedGeomMean ν T S := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let v : EuclideanSpace ℂ (Fin 2) := e₀ + e₁
  let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  let Pp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (1 / 2 : ℝ) • InnerProductSpace.rankOne ℂ v v
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (1 : ℝ) • Pp + (2 : ℝ) • (1 - Pp)
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (4 : ℝ) • P₀ + (8 : ℝ) • (1 - P₀)
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he0_norm : ‖e₀‖ = 1 := horth.1 0
  have he00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he0_norm]; norm_num
  have he11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 1]; norm_num
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have he10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have hv_sq : ‖v‖ ^ 2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, show v = e₀ + e₁ from rfl,
      inner_add_left, inner_add_right, inner_add_right, he00, he01, he10, he11]
    norm_num
  have hP0_nn : 0 ≤ P₀ := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hP0_norm : ‖P₀‖ = 1 := by
    rw [show P₀ = InnerProductSpace.rankOne ℂ e₀ e₀ from rfl,
      InnerProductSpace.norm_rankOne, he0_norm, mul_one]
  have hP0_le1 : P₀ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg P₀ hP0_nn).mp hP0_norm.le
  have hPp_nn : 0 ≤ Pp :=
    smul_nonneg (by norm_num)
      (nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self v))
  have hPp_norm : ‖Pp‖ = 1 := by
    rw [show Pp = (1 / 2 : ℝ) • InnerProductSpace.rankOne ℂ v v from rfl, norm_smul,
      Real.norm_of_nonneg (by norm_num), InnerProductSpace.norm_rankOne, ← sq, hv_sq]
    norm_num
  have hPp_le1 : Pp ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg Pp hPp_nn).mp hPp_norm.le
  obtain ⟨h1T, hT2⟩ := spectral_interval_of_proj_comb hPp_nn hPp_le1 (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨h4S, hS8⟩ := spectral_interval_of_proj_comb hP0_nn hP0_le1 (by norm_num : (4 : ℝ) ≤ 8)
  have hT_sp : IsStrictlyPositive T :=
    IsStrictlyPositive.of_le (CStarAlgebra.isStrictlyPositive_algebraMap_of_pos zero_lt_one) h1T
  have hS_sp : IsStrictlyPositive S :=
    IsStrictlyPositive.of_le (CStarAlgebra.isStrictlyPositive_algebraMap_of_pos (by norm_num)) h4S
  have hnoncomm : T ∘L S ≠ S ∘L T := by
    have hP0e0 : P₀ e₀ = e₀ := by
      rw [show P₀ = InnerProductSpace.rankOne ℂ e₀ e₀ from rfl, InnerProductSpace.rankOne_apply,
        he00, one_smul]
    have hP0e1 : P₀ e₁ = 0 := by
      rw [show P₀ = InnerProductSpace.rankOne ℂ e₀ e₀ from rfl, InnerProductSpace.rankOne_apply,
        he01, zero_smul]
    have hve0 : ⟪v, e₀⟫_ℂ = 1 := by
      rw [show v = e₀ + e₁ from rfl, inner_add_left, he00, he10, add_zero]
    have hPpe0 : Pp e₀ = (1 / 2 : ℂ) • v := by
      rw [show Pp = (1 / 2 : ℝ) • InnerProductSpace.rankOne ℂ v v from rfl,
        smul_apply, InnerProductSpace.rankOne_apply, hve0, one_smul,
        ← algebraMap_smul ℂ (1 / 2 : ℝ) v]
      norm_num
    have hSe0 : S e₀ = (4 : ℂ) • e₀ := by
      change ((4 : ℝ) • P₀ + (8 : ℝ) • (1 - P₀)) e₀ = (4 : ℂ) • e₀
      simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self, hP0e0, sub_self, smul_zero,
        add_zero]
      rw [← algebraMap_smul ℂ (4 : ℝ) e₀]
      norm_num
    have hSe1 : S e₁ = (8 : ℂ) • e₁ := by
      change ((4 : ℝ) • P₀ + (8 : ℝ) • (1 - P₀)) e₁ = (8 : ℂ) • e₁
      simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self, hP0e1, sub_zero, smul_zero,
        zero_add]
      rw [← algebraMap_smul ℂ (8 : ℝ) e₁]
      norm_num
    have hTe0 : T e₀ = (3 / 2 : ℂ) • e₀ - (1 / 2 : ℂ) • e₁ := by
      change ((1 : ℝ) • Pp + (2 : ℝ) • (1 - Pp)) e₀ = (3 / 2 : ℂ) • e₀ - (1 / 2 : ℂ) • e₁
      simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self, hPpe0,
        show v = e₀ + e₁ from rfl]
      rw [← algebraMap_smul ℂ (1 : ℝ), ← algebraMap_smul ℂ (2 : ℝ)]
      norm_num
      module
    have hTS_vec : (T ∘L S) e₀ = (6 : ℂ) • e₀ - (2 : ℂ) • e₁ := by
      rw [comp_apply, hSe0, map_smul, hTe0]
      module
    have hST_vec : (S ∘L T) e₀ = (6 : ℂ) • e₀ - (4 : ℂ) • e₁ := by
      rw [comp_apply, hTe0, map_sub, map_smul, map_smul, hSe0, hSe1]
      module
    have hTS_e0 : ((T ∘L S) e₀).ofLp 1 = -2 := by
      rw [hTS_vec, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp [e₀, e₁]
    have hST_e0 : ((S ∘L T) e₀).ofLp 1 = -4 := by
      rw [hST_vec, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp [e₀, e₁]
    intro heq
    have hcoord := congrArg (fun op : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (op e₀).ofLp 1) heq
    rw [hTS_e0, hST_e0] at hcoord
    norm_num at hcoord
  refine ⟨T, S, 1, 2, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num,
    hT_sp, hS_sp, hnoncomm, h1T, hT2, h4S, hS8, ?_⟩
  dsimp only
  set ν : ℝ := 1 / 2
  set α : ℝ := (ν * (1 - ν) / 2) * ((4 / 2 - 1) / (4 / 2)) ^ 2
  set β : ℝ := (ν * (1 - ν) / 2) * (8 / 1 - 1) ^ 2
  set G := CStarAlgebra.weightedGeomMean ν T S
  set Amean := CStarAlgebra.weightedArithMean ν T S
  have hν_mem : ν ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG_sp : IsStrictlyPositive G :=
    CStarAlgebra.isStrictlyPositive_weightedGeomMean hT_sp hS_sp
  have hX_gt1 : ∀ x ∈ spectrum ℝ (CFC.conjSqrt T⁻¹ʳ S), 1 < x := by
    intro x hx
    have hspec := CStarAlgebra.spectrum_conjSqrt_ringInverse_caseOne
      (m := 1) (m' := 2) (M' := 4) (M := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT_sp hS_sp h1T hT2 h4S hS8 x hx
    linarith [hspec.1]
  have hc1_gt1 : 1 < CStarAlgebra.expR (-1) α := by
    rw [CStarAlgebra.expR_neg_one]
    have hα_val : α = 1 / 32 := by dsimp only [α, ν]; norm_num
    rw [hα_val]
    norm_num
  have h1_lt : G < CStarAlgebra.expR (-1) α • G := by
    refine lt_of_le_of_ne ?_ ?_
    · have hsub_nn : 0 ≤ (CStarAlgebra.expR (-1) α - 1) • G :=
        smul_nonneg (sub_nonneg.mpr hc1_gt1.le) hG_sp.nonneg
      rw [sub_smul, one_smul, sub_nonneg] at hsub_nn
      exact hsub_nn
    · intro heq
      have hzero : (CStarAlgebra.expR (-1) α - 1) • G = 0 := by
        rw [sub_smul, one_smul, ← heq, sub_self]
      obtain ⟨u, hu_mul, _⟩ := isUnit_iff_exists.mp hG_sp.isUnit
      have hmul := congrArg (· * u) hzero
      rw [smul_mul_assoc, hu_mul, zero_mul] at hmul
      have hnorm : ‖(CStarAlgebra.expR (-1) α - 1) • (1 :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = 0 := by
        rw [hmul, norm_zero]
      rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_eq_zero] at hnorm
      linarith
  have hlo_le : CStarAlgebra.expR (-1) α • G ≤ Amean :=
    CStarAlgebra.expR_smul_weightedGeomMean_le_weightedArithMean
      (m := 1) (m' := 2) (M' := 4) (M := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hT_sp hS_sp hν_mem ⟨le_rfl, by norm_num⟩ (Or.inl ⟨h1T, hT2, h4S, hS8⟩)
  have h2_lt : CStarAlgebra.expR (-1) α • G < Amean :=
    lt_of_le_of_ne hlo_le fun heq ↦
      hnoncomm (commute_of_furuichi_midpoint_eq hT_sp hS_sp hX_gt1 heq)
  have hhi_le : Amean ≤ CStarAlgebra.expR 1 β • G :=
    CStarAlgebra.weightedArithMean_le_expR_smul_weightedGeomMean
      (m := 1) (m' := 2) (M' := 4) (M := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hT_sp hS_sp hν_mem ⟨by norm_num, le_rfl⟩ (Or.inl ⟨h1T, hT2, h4S, hS8⟩)
  have h3_lt : Amean < CStarAlgebra.expR 1 β • G :=
    lt_of_le_of_ne hhi_le fun heq ↦
      hnoncomm (commute_of_furuichi_midpoint_eq hT_sp hS_sp hX_gt1 heq.symm)
  exact ⟨h1_lt, h2_lt, h3_lt⟩

end FinTwoWitness

end ContinuousLinearMap
