/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.MeasureTheory.Function.LpSeminorm.Multiplier

/-!
# Multivariate Torus Shifts, Hilbert Bases, and the Gathage–Mandrekar Theorem

Develops coordinate bilateral shift operators `UnitAddTorus.torusShift` on vector-valued
$L^2(\mathbb{T}^d; K)$ over `UnitAddTorus d = (ℝ / ℤ)^d` (`[Fintype d]`), constructs the
canonical Fourier-shift Hilbert basis `UnitAddTorus.torusLpHilbertBasis` without any separability
assumption on the fiber Hilbert space $K$, and proves the multivariate Laurent commutant theorem and
the Gathage–Mandrekar characterization of jointly reducing subspaces of $L^2(\mathbb{T}^d)$.

## Main declarations

* Coordinate shifts: `UnitAddTorus.coordChar`, `UnitAddTorus.coordCharLp`,
  `UnitAddTorus.coordCharPow`, `UnitAddTorus.coordCharPowLp`, `UnitAddTorus.torusShift`,
  `UnitAddTorus.torusShiftPow`, `UnitAddTorus.isometry_torusShiftPow`,
  `UnitAddTorus.isometry_torusShift`, `UnitAddTorus.commute_torusShiftPow`,
  `UnitAddTorus.commute_torusShift`, `UnitAddTorus.adjoint_torusShiftPow`,
  `UnitAddTorus.adjoint_torusShift`, `UnitAddTorus.isUnit_torusShiftPow`,
  `UnitAddTorus.isUnit_torusShift`, `UnitAddTorus.zpow_isUnit_torusShift`.
* Vector-valued torus $L^2$ basis: `UnitAddTorus.constTorusLp`,
  `UnitAddTorus.torusLpHilbertBasis`, `UnitAddTorus.torusLpHilbertBasis_apply`,
  `UnitAddTorus.torusLpHilbertBasis_finTwo_apply`.
* Multivariate Laurent commutant & Gathage–Mandrekar reducing subspace theorem:
  `UnitAddTorus.commute_torusShift_iff_exists_multiplicationOperator`,
  `UnitAddTorus.indicatorSubmodule`, `UnitAddTorus.mem_indicatorSubmodule_iff`,
  `UnitAddTorus.isClosed_indicatorSubmodule`,
  `UnitAddTorus.isReducing_torusShift_indicatorSubmodule`,
  `UnitAddTorus.isReducing_torusShift_iff_exists_measurableSet`,
  `UnitAddTorus.isReducing_finTwo_torusShift_iff`,
  `UnitAddTorus.indicatorSubmodule_eq_iff_ae_symmDiff`.

## Formalization Notes

None.

## References

* A. Aguilera, C. Cabrelli, D. Carbajal, V. Paternostro, *Frames by orbits of two operators that
  commute*, arXiv:2206.11660 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace UnitAddTorus

/-! ### 1. Coordinate Characters and Bilateral Shift Operators on `L²(𝕋ᵈ, K)` -/

section CoordChar

variable {d : Type*}

/-- The `k`-th Fourier character in the `i`-th coordinate on `UnitAddTorus d`. -/
def coordCharPow (i : d) (k : ℤ) : C(UnitAddTorus d, ℂ) where
  toFun z := AddCircle.fourier (T := (1 : ℝ)) k (z i)
  continuous_toFun := (AddCircle.fourier (T := (1 : ℝ)) k).continuous.comp (continuous_apply i)

/-- The fundamental coordinate character `z ↦ zᵢ` on `UnitAddTorus d`. -/
def coordChar (i : d) : C(UnitAddTorus d, ℂ) :=
  coordCharPow i 1

/-- Definitional unfolding of `coordChar`. -/
theorem coordChar_def (i : d) : coordChar i = coordCharPow i 1 := by rfl

@[simp]
theorem coordCharPow_apply (i : d) (k : ℤ) (z : UnitAddTorus d) :
    coordCharPow i k z = AddCircle.fourier (T := (1 : ℝ)) k (z i) := by rfl

@[simp]
theorem coordChar_apply (i : d) (z : UnitAddTorus d) :
    coordChar i z = AddCircle.fourier (T := (1 : ℝ)) 1 (z i) := by rfl

@[simp]
theorem coordCharPow_zero (i : d) : coordCharPow i 0 = (1 : C(UnitAddTorus d, ℂ)) := by
  ext z; simp

@[simp]
theorem coordCharPow_one (i : d) : coordCharPow i 1 = coordChar i := by rfl

/-- Additivity of exponents for `coordCharPow`. -/
theorem coordCharPow_add (i : d) (m n : ℤ) :
    coordCharPow i (m + n) = coordCharPow i m * coordCharPow i n := by
  ext z; simp

/-- Negation of exponents conjugates `coordCharPow`. -/
theorem coordCharPow_neg (i : d) (k : ℤ) :
    coordCharPow i (-k) = star (coordCharPow i k) := by
  ext z; simp

/-- Pointwise unit modulus of `coordCharPow`. -/
theorem norm_coordCharPow_apply (i : d) (k : ℤ) (z : UnitAddTorus d) :
    ‖coordCharPow i k z‖ = 1 := by
  rw [coordCharPow_apply, AddCircle.fourier_apply, Circle.norm_coe]

/-- Identifying `coordChar i` with `mFourier (Pi.single i 1)`. -/
theorem coordChar_eq_mFourier_single [Fintype d] [DecidableEq d] (i : d) :
    coordChar i = mFourier (Pi.single i 1) := by
  ext z; simp [mFourier_single]

end CoordChar

section TorusShifts

variable {d K : Type*} [Fintype d]

/-- The essentially bounded class of `coordCharPow i k` on `UnitAddTorus d`. -/
abbrev coordCharPowLp (i : d) (k : ℤ) : Lp ℂ ∞ (volume : Measure (UnitAddTorus d)) :=
  ContinuousMap.toLp (E := ℂ) ∞ volume ℂ (coordCharPow i k)

/-- The essentially bounded class of `coordChar i` on `UnitAddTorus d`. -/
abbrev coordCharLp (i : d) : Lp ℂ ∞ (volume : Measure (UnitAddTorus d)) :=
  ContinuousMap.toLp (E := ℂ) ∞ volume ℂ (coordChar i)

/-- Almost-everywhere evaluation of `coordCharPowLp`. -/
theorem coeFn_coordCharPowLp (i : d) (k : ℤ) :
    (coordCharPowLp i k : UnitAddTorus d → ℂ) =ᵐ[volume] coordCharPow i k :=
  ContinuousMap.coeFn_toLp volume (coordCharPow i k)

/-- Almost-everywhere unit modulus of `coordCharPowLp`. -/
theorem ae_norm_coordCharPowLp_eq_one (i : d) (k : ℤ) :
    ∀ᵐ z ∂(volume : Measure (UnitAddTorus d)), ‖coordCharPowLp i k z‖ = 1 := by
  filter_upwards [coeFn_coordCharPowLp i k] with z hz
  rw [hz, norm_coordCharPow_apply]

@[simp]
theorem star_coordCharPowLp (i : d) (k : ℤ) :
    star (coordCharPowLp i k) = coordCharPowLp i (-k) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (coordCharPowLp i k), coeFn_coordCharPowLp i k,
    coeFn_coordCharPowLp i (-k)] with z hstar hk hneg
  rw [hstar, Pi.star_apply, hk, hneg, coordCharPow_apply, coordCharPow_apply,
    AddCircle.fourier_neg, RCLike.star_def]

@[simp]
theorem coordCharPowLp_zero (i : d) :
    coordCharPowLp i 0 = Lp.const ∞ (volume : Measure (UnitAddTorus d)) (1 : ℂ) := by
  apply Lp.ext
  filter_upwards [coeFn_coordCharPowLp i 0,
    Lp.coeFn_const (p := ∞) (μ := (volume : Measure (UnitAddTorus d))) (c := (1 : ℂ))]
    with z hz hc
  rw [hz, hc, coordCharPow_zero, one_apply, Function.const_apply]

/-- Multiplicativity of `coordCharPowLp` in the integer exponent. -/
theorem coordCharPowLp_mul (i : d) (m n : ℤ) :
    coordCharPowLp i m * coordCharPowLp i n = coordCharPowLp i (m + n) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (coordCharPowLp i m) (coordCharPowLp i n),
    coeFn_coordCharPowLp i m, coeFn_coordCharPowLp i n, coeFn_coordCharPowLp i (m + n)]
    with z hmul hm hn hmn
  rw [hmul, Pi.mul_apply, hm, hn, hmn, coordCharPow_apply, coordCharPow_apply,
    coordCharPow_apply, AddCircle.fourier_add]

variable [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Multiplication by the `k`-th power of the `i`-th coordinate character on `L²(𝕋ᵈ, K)`. -/
def torusShiftPow (i : d) (k : ℤ) :
    Lp K 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
      Lp K 2 (volume : Measure (UnitAddTorus d)) :=
  Lp.multiplicationOperator (E := K) (coordCharPowLp i k)

/-- The `i`-th bilateral coordinate shift `(Uᵢ f)(z) = zᵢ f(z)` on `L²(𝕋ᵈ, K)`. -/
def torusShift (i : d) :
    Lp K 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
      Lp K 2 (volume : Measure (UnitAddTorus d)) :=
  Lp.multiplicationOperator (E := K) (coordCharLp i)

/-- Definitional unfolding of `torusShift`. -/
theorem torusShift_def (i : d) :
    (torusShift (K := K) i) = Lp.multiplicationOperator (E := K) (coordCharLp i) := by rfl

/-- Definitional unfolding of `torusShiftPow`. -/
theorem torusShiftPow_def (i : d) (k : ℤ) :
    (torusShiftPow (K := K) i k) = Lp.multiplicationOperator (E := K) (coordCharPowLp i k) := by
  rfl

@[simp]
theorem torusShiftPow_zero (i : d) :
    torusShiftPow (K := K) i 0 = 1 := by
  rw [torusShiftPow_def, coordCharPowLp_zero, Lp.multiplicationOperator_const]
  simp [ContinuousLinearMap.one_def]

@[simp]
theorem torusShiftPow_one (i : d) :
    torusShiftPow (K := K) i 1 = torusShift i := by rfl

/-- Composition law for coordinate shift powers. -/
theorem torusShiftPow_comp_torusShiftPow (i : d) (m n : ℤ) :
    torusShiftPow (K := K) i m ∘L torusShiftPow i n = torusShiftPow i (m + n) := by
  rw [torusShiftPow_def, torusShiftPow_def, torusShiftPow_def,
    Lp.multiplicationOperator_comp_multiplicationOperator, coordCharPowLp_mul]

/-- Compatibility of `torusShiftPow` with natural-number operator powers. -/
theorem torusShiftPow_natCast (i : d) (m : ℕ) :
    torusShiftPow (K := K) i (m : ℤ) = (torusShift i) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ, add_comm, ← torusShiftPow_comp_torusShiftPow, ← torusShiftPow_one, ih,
        pow_succ']
      rfl

/-- Almost-everywhere formula for `torusShiftPow`. -/
theorem torusShiftPow_ae (i : d) (k : ℤ)
    (f : Lp K 2 (volume : Measure (UnitAddTorus d))) :
    (torusShiftPow (K := K) i k f : UnitAddTorus d → K) =ᵐ[volume]
      fun z ↦ AddCircle.fourier (T := (1 : ℝ)) k (z i) • f z := by
  filter_upwards [Lp.multiplicationOperator_ae (coordCharPowLp i k) f,
    coeFn_coordCharPowLp i k] with z hmul hc
  rw [torusShiftPow_def, hmul, hc, coordCharPow_apply]

/-- Almost-everywhere formula for `torusShift`. -/
theorem torusShift_ae (i : d) (f : Lp K 2 (volume : Measure (UnitAddTorus d))) :
    (torusShift (K := K) i f : UnitAddTorus d → K) =ᵐ[volume]
      fun z ↦ AddCircle.fourier (T := (1 : ℝ)) 1 (z i) • f z :=
  torusShiftPow_ae i 1 f

@[simp]
theorem norm_torusShiftPow_apply (i : d) (k : ℤ)
    (f : Lp K 2 (volume : Measure (UnitAddTorus d))) :
    ‖torusShiftPow (K := K) i k f‖ = ‖f‖ := by
  rw [torusShiftPow_def]
  exact Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
    (ae_norm_coordCharPowLp_eq_one i k) f

@[simp]
theorem norm_torusShift_apply (i : d) (f : Lp K 2 (volume : Measure (UnitAddTorus d))) :
    ‖torusShift (K := K) i f‖ = ‖f‖ :=
  norm_torusShiftPow_apply i 1 f

/-- Each coordinate shift power on `L²(𝕋ᵈ, K)` is a linear isometry. -/
theorem isometry_torusShiftPow (i : d) (k : ℤ) : Isometry (torusShiftPow (K := K) i k) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_torusShiftPow_apply i k)

/-- Each bilateral coordinate shift `torusShift i` on `L²(𝕋ᵈ, K)` is a linear isometry. -/
theorem isometry_torusShift (i : d) : Isometry (torusShift (K := K) i) :=
  isometry_torusShiftPow i 1

/-- Any two coordinate shift powers commute. -/
theorem commute_torusShiftPow (i j : d) (m n : ℤ) :
    Commute (torusShiftPow (K := K) i m) (torusShiftPow j n) := by
  rw [torusShiftPow_def, torusShiftPow_def]
  exact Lp.commute_multiplicationOperator _ _

/-- Any two coordinate shifts on `L²(𝕋ᵈ, K)` commute. -/
theorem commute_torusShift (i j : d) :
    Commute (torusShift (K := K) i) (torusShift j) :=
  commute_torusShiftPow i j 1 1

/-- `torusShiftPow i k` is a unit in `End ℂ L²(𝕋ᵈ, K)`, with inverse `torusShiftPow i (-k)`. -/
theorem isUnit_torusShiftPow (i : d) (k : ℤ) : IsUnit (torusShiftPow (K := K) i k) := by
  refine ⟨⟨torusShiftPow i k, torusShiftPow i (-k), ?_, ?_⟩, rfl⟩
  · rw [ContinuousLinearMap.mul_def, torusShiftPow_comp_torusShiftPow, add_neg_cancel,
      torusShiftPow_zero]
  · rw [ContinuousLinearMap.mul_def, torusShiftPow_comp_torusShiftPow, neg_add_cancel,
      torusShiftPow_zero]

/-- Each bilateral coordinate shift `torusShift i` is boundedly invertible. -/
theorem isUnit_torusShift (i : d) : IsUnit (torusShift (K := K) i) :=
  isUnit_torusShiftPow i 1

@[simp]
theorem zpow_isUnit_torusShift (i : d) (k : ℤ) :
    (((isUnit_torusShift (K := K) i).unit ^ k : _) :
      Lp K 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
        Lp K 2 (volume : Measure (UnitAddTorus d))) = torusShiftPow i k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
      rw [zpow_add, Units.val_mul, ih]
      simp only [zpow_one, IsUnit.unit_spec, ContinuousLinearMap.mul_def]
      exact torusShiftPow_comp_torusShiftPow i m 1
  | pred m ih =>
      rw [sub_eq_add_neg, zpow_add, Units.val_mul, ih]
      simp only [zpow_neg_one, ContinuousLinearMap.mul_def]
      set u := (isUnit_torusShift (K := K) i).unit
      have hinv : (↑(u⁻¹) : Lp K 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
          Lp K 2 (volume : Measure (UnitAddTorus d))) = torusShiftPow i (-1) := by
        apply ContinuousLinearMap.ext fun f ↦ ?_
        have hu : (u : Lp K 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
            Lp K 2 (volume : Measure (UnitAddTorus d))) = torusShift i := rfl
        have hmul : (torusShift (K := K) i) ((↑(u⁻¹) : _ →L[ℂ] _) f) =
            torusShift i (torusShiftPow i (-1) f) := by
          rw [← hu, ← mul_apply_eq_comp, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, one_apply_eq_self, hu, ← ContinuousLinearMap.comp_apply,
            ← torusShiftPow_one i, torusShiftPow_comp_torusShiftPow, add_neg_cancel,
            torusShiftPow_zero, one_apply_eq_self]
        exact (isometry_torusShift i).injective hmul
      rw [hinv, torusShiftPow_comp_torusShiftPow]

end TorusShifts

section TorusShiftAdjoint

variable {d K : Type*} [Fintype d] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

@[simp]
theorem adjoint_torusShiftPow (i : d) (k : ℤ) :
    ContinuousLinearMap.adjoint (torusShiftPow (K := K) i k) = torusShiftPow i (-k) := by
  rw [torusShiftPow_def, torusShiftPow_def, Lp.adjoint_multiplicationOperator, star_coordCharPowLp]

@[simp]
theorem adjoint_torusShift (i : d) :
    ContinuousLinearMap.adjoint (torusShift (K := K) i) = torusShiftPow i (-1) :=
  adjoint_torusShiftPow i 1

/-- Right-inverse adjoint identity for `torusShift`. -/
theorem torusShift_comp_adjoint (i : d) :
    torusShift (K := K) i ∘L (torusShift i).adjoint = 1 := by
  rw [adjoint_torusShift, ← torusShiftPow_one i, torusShiftPow_comp_torusShiftPow, add_neg_cancel,
    torusShiftPow_zero]

/-- Left-inverse adjoint identity for `torusShift`. -/
theorem adjoint_comp_torusShift (i : d) :
    (torusShift (K := K) i).adjoint ∘L torusShift i = 1 := by
  rw [adjoint_torusShift, ← torusShiftPow_one i, torusShiftPow_comp_torusShiftPow, neg_add_cancel,
    torusShiftPow_zero]

end TorusShiftAdjoint

/-! ### 2. Vector-Valued `L²(𝕋ᵈ, K)` Hilbert Basis -/

section TorusHilbertBasis

variable {d K : Type*} [Fintype d]

private abbrev mFourierVolLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : d → ℤ) :
    Lp ℂ p (volume : Measure (UnitAddTorus d)) :=
  ContinuousMap.toLp (E := ℂ) p volume ℂ (mFourier n)

private theorem coeFn_mFourierVolLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : d → ℤ) :
    (mFourierVolLp (d := d) p n : UnitAddTorus d → ℂ) =ᵐ[volume] mFourier n :=
  ContinuousMap.coeFn_toLp volume (mFourier n)

private theorem span_mFourierVolLp_closure_eq_top :
    (Submodule.span ℂ (Set.range (mFourierVolLp (d := d) 2))).topologicalClosure = ⊤ := by
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
    Function.comp_def] using
    (ContinuousMap.toLp_denseRange ℂ (volume : Measure (UnitAddTorus d)) ℂ
      (by simp : (2 : ℝ≥0∞) ≠ ∞)).topologicalClosure_map_submodule span_mFourier_closure_eq_top

private theorem inner_mFourier_eq_ite (m n : d → ℤ) :
    (∫ z : UnitAddTorus d, conj (mFourier m z) * mFourier n z) = if m = n then 1 else 0 := by
  have hprod : (fun z : UnitAddTorus d ↦ conj (mFourier m z) * mFourier n z) =
      mFourier (n - m) := by
    funext z
    rw [← mFourier_neg, ← mFourier_add, neg_add_eq_sub]
  rw [hprod, TauCeti.UnitAddTorus.integral_mFourier]
  simp [sub_eq_zero, eq_comm]

/-- The isometric embedding of constant functions `K → L²(𝕋ᵈ, K)`. -/
def constTorusLp [NormedAddCommGroup K] [NormedSpace ℂ K] :
    K →L[ℂ] Lp K 2 (volume : Measure (UnitAddTorus d)) :=
  Lp.constL 2 (volume : Measure (UnitAddTorus d)) ℂ

/-- Definitional unfolding of `constTorusLp`. -/
theorem constTorusLp_def [NormedAddCommGroup K] [NormedSpace ℂ K] :
    (constTorusLp (d := d) (K := K)) = Lp.constL 2 (volume : Measure (UnitAddTorus d)) ℂ := by
  rfl

theorem constTorusLp_apply [NormedAddCommGroup K] [NormedSpace ℂ K] (x : K) :
    constTorusLp (d := d) x = Lp.const 2 (volume : Measure (UnitAddTorus d)) x := by rfl

@[simp]
theorem norm_constTorusLp [NormedAddCommGroup K] [NormedSpace ℂ K] (x : K) :
    ‖constTorusLp (d := d) x‖ = ‖x‖ := by
  rw [constTorusLp_apply]
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
    ⟨by rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, Measure.pi_univ]; simp⟩
  simpa [MeasureTheory.probReal_univ] using Lp.norm_const'
    (μ := (volume : Measure (UnitAddTorus d))) (p := 2) (c := x)
    (by norm_num) (by norm_num)

/-- Almost-everywhere evaluation of a constant function in `L²(𝕋ᵈ, K)`. -/
theorem coeFn_constTorusLp [NormedAddCommGroup K] [NormedSpace ℂ K] (x : K) :
    (constTorusLp (d := d) x : UnitAddTorus d → K) =ᵐ[volume] fun _ ↦ x :=
  Lp.coeFn_const 2 (volume : Measure (UnitAddTorus d)) x

variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private def torusLpMode {ι : Type*} (b : HilbertBasis ι ℂ K) (n : d → ℤ) (i : ι) :
    Lp K 2 (volume : Measure (UnitAddTorus d)) :=
  Lp.multiplicationOperator (E := K) (mFourierVolLp ∞ n) (constTorusLp (b i))

private theorem torusLpMode_ae {ι : Type*} (b : HilbertBasis ι ℂ K) (n : d → ℤ) (i : ι) :
    (torusLpMode (d := d) b n i : UnitAddTorus d → K) =ᵐ[volume]
      fun z ↦ mFourier n z • b i := by
  filter_upwards [Lp.multiplicationOperator_ae (E := K) (mFourierVolLp ∞ n) (constTorusLp (b i)),
    coeFn_mFourierVolLp (d := d) ∞ n, coeFn_constTorusLp (d := d) (b i)] with z h1 h2 h3
  rw [torusLpMode, h1, h2, h3]

private theorem orthonormal_torusLpMode {ι : Type*} (b : HilbertBasis ι ℂ K) :
    Orthonormal ℂ (fun p : (d → ℤ) × ι ↦ torusLpMode (d := d) b p.1 p.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨m, i⟩ ⟨n, j⟩
  have hint : ⟪torusLpMode (d := d) b m i, torusLpMode b n j⟫_ℂ =
      (∫ z : UnitAddTorus d, conj (mFourier m z) * mFourier n z) * ⟪b i, b j⟫_ℂ := by
    rw [L2.inner_def]
    calc ∫ z : UnitAddTorus d, ⟪torusLpMode b m i z, torusLpMode b n j z⟫_ℂ
        = ∫ z : UnitAddTorus d, (conj (mFourier m z) * mFourier n z) * ⟪b i, b j⟫_ℂ := by
            refine integral_congr_ae ?_
            filter_upwards [torusLpMode_ae b m i, torusLpMode_ae b n j] with z hm hn
            rw [hm, hn, inner_smul_left, inner_smul_right, mul_assoc]
      _ = (∫ z : UnitAddTorus d, conj (mFourier m z) * mFourier n z) * ⟪b i, b j⟫_ℂ :=
            integral_mul_const _ _
  rw [hint, inner_mFourier_eq_ite, orthonormal_iff_ite.mp b.orthonormal i j]
  by_cases hmn : m = n <;> by_cases hij : i = j <;> simp [hmn, hij]

private theorem inner_mFourierVolLp_comp_innerSL {ι : Type*} (b : HilbertBasis ι ℂ K)
    (n : d → ℤ) (i : ι) (f : Lp K 2 (volume : Measure (UnitAddTorus d))) :
    ⟪mFourierVolLp (d := d) 2 n, (innerSL ℂ (b i)).compLpL 2 volume f⟫_ℂ =
      ⟪torusLpMode b n i, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mFourierVolLp (d := d) 2 n, (innerSL ℂ (b i)).coeFn_compLpL f,
    torusLpMode_ae (d := d) b n i] with z hn hc ht
  rw [hn, hc, ht, innerSL_apply_apply, inner_smul_left, RCLike.inner_apply, mul_comm]

private theorem ae_inner_eq_zero_of_orthogonal_torusLpMode {ι : Type*}
    (b : HilbertBasis ι ℂ K) (f : Lp K 2 (volume : Measure (UnitAddTorus d)))
    (hf : ∀ n i, ⟪torusLpMode (d := d) b n i, f⟫_ℂ = 0) (i : ι) :
    ∀ᵐ z ∂(volume : Measure (UnitAddTorus d)), ⟪b i, f z⟫_ℂ = 0 := by
  let g : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) := (innerSL ℂ (b i)).compLpL 2 volume f
  have hg_orth : g ∈ (Submodule.span ℂ (Set.range (mFourierVolLp (d := d) 2)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨n, rfl⟩ := hx
        rw [inner_mFourierVolLp_comp_innerSL, hf n i]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul c _ _ h1 => rw [inner_smul_left, h1, mul_zero]
  have hbot : (Submodule.span ℂ (Set.range (mFourierVolLp (d := d) 2)))ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure (Submodule.span ℂ (Set.range (mFourierVolLp (d := d) 2))),
      span_mFourierVolLp_closure_eq_top, Submodule.top_orthogonal_eq_bot]
  rw [hbot, Submodule.mem_bot] at hg_orth
  have hzero : (g : UnitAddTorus d → ℂ) =ᵐ[volume] 0 := by
    rw [hg_orth]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus d))
  filter_upwards [hzero, (innerSL ℂ (b i)).coeFn_compLpL f] with z hz hcomp
  rw [← innerSL_apply_apply (𝕜 := ℂ), ← hcomp, hz, Pi.zero_apply]

private theorem eq_zero_of_orthogonal_torusLpMode {ι : Type*}
    (b : HilbertBasis ι ℂ K) (f : Lp K 2 (volume : Measure (UnitAddTorus d)))
    (hf : ∀ n i, ⟪torusLpMode (d := d) b n i, f⟫_ℂ = 0) : f = 0 := by
  classical
  have hf_sm : StronglyMeasurable (f : UnitAddTorus d → K) := Lp.stronglyMeasurable f
  obtain ⟨D, hDc, hDs⟩ := hf_sm.isSeparable_range
  let I₀ : Set ι := ⋃ y ∈ D, Function.support fun i ↦ ‖b.repr y i‖ ^ (2 : ℝ≥0∞).toReal
  have hI₀ : I₀.Countable := hDc.biUnion fun y _ ↦
    ((lp.memℓp (b.repr y)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).countable_support
  have h_ae_I₀ : ∀ᵐ z ∂(volume : Measure (UnitAddTorus d)), ∀ i ∈ I₀, ⟪b i, f z⟫_ℂ = 0 := by
    rw [ae_ball_iff hI₀]
    exact fun i _ ↦ ae_inner_eq_zero_of_orthogonal_torusLpMode b f hf i
  have h_out : ∀ (y : K) (i : ι), y ∈ closure D → i ∉ I₀ → ⟪b i, y⟫_ℂ = 0 := by
    intro y i hy hi
    have hclosed : IsClosed {w : K | ⟪b i, w⟫_ℂ = 0} :=
      isClosed_eq (innerSL ℂ (b i)).continuous continuous_const
    refine hclosed.closure_subset_iff.mpr (fun u hu ↦ ?_) hy
    change ⟪b i, u⟫_ℂ = 0
    rw [← HilbertBasis.repr_apply_apply]
    by_contra hne
    have hpow : ‖b.repr u i‖ ^ (2 : ℝ≥0∞).toReal ≠ 0 := fun h0 ↦
      hne (norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) (by norm_num)).mp h0))
    exact hi (Set.mem_biUnion hu hpow)
  have hf_zero : (f : UnitAddTorus d → K) =ᵐ[volume] 0 := by
    filter_upwards [h_ae_I₀] with z hz
    rw [Pi.zero_apply]
    refine b.repr.injective ?_
    rw [map_zero]
    ext i
    rw [b.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
    by_cases hi : i ∈ I₀
    · exact hz i hi
    · exact h_out (f z) i (hDs ⟨z, rfl⟩) hi
  exact Lp.ext (hf_zero.trans (Lp.coeFn_zero K 2 volume).symm)

variable [CompleteSpace K]

/-- **Fourier-shift Hilbert basis of `L²(𝕋ᵈ, K)`**: for any Hilbert basis `{bᵢ}` of `K`, the
vectors `z ↦ eₙ(z) • bᵢ` (`n : d → ℤ`, `i : ι`) form a Hilbert basis of `L²(𝕋ᵈ, K)`, without any
separability assumption on `K`. -/
def torusLpHilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ K) :
    HilbertBasis ((d → ℤ) × ι) ℂ (Lp K 2 (volume : Measure (UnitAddTorus d))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_torusLpMode b) (by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine eq_zero_of_orthogonal_torusLpMode b f fun n i ↦ ?_
    exact (Submodule.mem_orthogonal _ _).mp hf _
      (Submodule.subset_span ⟨(n, i), rfl⟩))

@[simp]
theorem torusLpHilbertBasis_apply {ι : Type*} (b : HilbertBasis ι ℂ K) (n : d → ℤ) (i : ι) :
    torusLpHilbertBasis (d := d) b (n, i) =
      Lp.multiplicationOperator (E := K) (ContinuousMap.toLp ∞ volume ℂ (mFourier n))
        (constTorusLp (b i)) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) (n, i)

/-- Two-dimensional specialization expressing `torusLpHilbertBasis b (![k, j], i)` via
coordinate shift powers. -/
theorem torusLpHilbertBasis_finTwo_apply {ι : Type*} (b : HilbertBasis ι ℂ K) (k j : ℤ) (i : ι) :
    torusLpHilbertBasis (d := Fin 2) b (![k, j], i) =
      (torusShiftPow (d := Fin 2) 0 k ∘L torusShiftPow 1 j) (constTorusLp (b i)) := by
  rw [torusLpHilbertBasis_apply, ContinuousLinearMap.comp_apply, torusShiftPow_def,
    torusShiftPow_def,
    ← ContinuousLinearMap.comp_apply (Lp.multiplicationOperator (E := K) (coordCharPowLp 0 k))
      (Lp.multiplicationOperator (E := K) (coordCharPowLp 1 j)),
    Lp.multiplicationOperator_comp_multiplicationOperator]
  refine congrArg (fun a ↦ Lp.multiplicationOperator (E := K) a (constTorusLp (b i))) ?_
  apply Lp.ext
  filter_upwards [coeFn_mFourierVolLp (d := Fin 2) ∞ ![k, j],
    Lp.coeFn_mul (coordCharPowLp (d := Fin 2) 0 k) (coordCharPowLp 1 j),
    coeFn_coordCharPowLp (d := Fin 2) 0 k, coeFn_coordCharPowLp (d := Fin 2) 1 j]
    with z hm hmul h0 h1
  rw [hm, hmul, Pi.mul_apply, h0, h1, mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    coordCharPow_apply, coordCharPow_apply]

end TorusHilbertBasis

/-! ### 3. Multivariate Laurent Commutant and the Gathage–Mandrekar Reducing Subspace Theorem -/

section GathageMandrekar

variable {d : Type*} [Fintype d]

private def partialCoordProd (n : d → ℤ) (s : Finset d) : C(UnitAddTorus d, ℂ) where
  toFun z := ∏ i ∈ s, AddCircle.fourier (T := (1 : ℝ)) (n i) (z i)
  continuous_toFun := by fun_prop

private theorem commute_torusShiftPow_of_commute {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {W : Lp K 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
      Lp K 2 (volume : Measure (UnitAddTorus d))}
    (hW : ∀ i : d, Commute W (torusShift i)) (i : d) (k : ℤ) :
    Commute W (torusShiftPow (K := K) i k) := by
  induction k using Int.induction_on with
  | zero => rw [torusShiftPow_zero]; exact Commute.one_right W
  | succ m ih =>
      rw [← torusShiftPow_comp_torusShiftPow i m 1, torusShiftPow_one,
        ← ContinuousLinearMap.mul_def]
      exact ih.mul_right (hW i)
  | pred m ih =>
      have hadj : Commute W (torusShift (K := K) i).adjoint := by
        rw [Commute, SemiconjBy]
        apply ContinuousLinearMap.ext fun f ↦ ?_
        have hcom : torusShift (K := K) i (W ((torusShift i).adjoint f)) =
            W (torusShift i ((torusShift i).adjoint f)) := by
          simpa only [mul_apply_eq_comp] using
            congrArg (fun T : Lp K 2 volume →L[ℂ] Lp K 2 volume ↦
              T ((torusShift i).adjoint f)) (hW i).eq.symm
        calc (W * (torusShift (K := K) i).adjoint) f
            = W ((torusShift i).adjoint f) := by rw [mul_apply_eq_comp]
          _ = ((torusShift i).adjoint ∘L torusShift i) (W ((torusShift i).adjoint f)) := by
                rw [adjoint_comp_torusShift, one_apply_eq_self]
          _ = (torusShift i).adjoint (torusShift i (W ((torusShift i).adjoint f))) := rfl
          _ = (torusShift i).adjoint (W (torusShift i ((torusShift i).adjoint f))) := by rw [hcom]
          _ = (torusShift i).adjoint (W ((torusShift i ∘L (torusShift i).adjoint) f)) := rfl
          _ = (torusShift (K := K) i).adjoint (W f) := by
                rw [torusShift_comp_adjoint, one_apply_eq_self]
          _ = ((torusShift (K := K) i).adjoint * W) f := (mul_apply_eq_comp _ _ f).symm
      rw [sub_eq_add_neg, ← torusShiftPow_comp_torusShiftPow i (-↑m) (-1), ← adjoint_torusShift,
        ← ContinuousLinearMap.mul_def]
      exact ih.mul_right hadj

private theorem multiplicationOperator_mFourierVolLp_commute {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {W : Lp K 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
      Lp K 2 (volume : Measure (UnitAddTorus d))}
    (hW : ∀ i : d, Commute W (torusShift i)) (n : d → ℤ) :
    Commute W (Lp.multiplicationOperator (E := K) (mFourierVolLp ∞ n)) := by
  have hprod : ∀ s : Finset d, Commute W (Lp.multiplicationOperator (E := K)
      (ContinuousMap.toLp (E := ℂ) ∞ volume ℂ (partialCoordProd n s))) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        have h1 : (ContinuousMap.toLp (E := ℂ) ∞ (volume : Measure (UnitAddTorus d)) ℂ
            (partialCoordProd n ∅) : Lp ℂ ∞ volume) = Lp.const ∞ volume (1 : ℂ) := by
          apply Lp.ext
          filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) volume
              (partialCoordProd n ∅),
            Lp.coeFn_const (p := ∞) (μ := (volume : Measure (UnitAddTorus d))) (c := (1 : ℂ))]
            with z h1 h2
          rw [h1, h2, partialCoordProd, ContinuousMap.coe_mk, Finset.prod_empty,
            Function.const_apply]
        rw [h1, Lp.multiplicationOperator_const]
        simpa [ContinuousLinearMap.one_def] using Commute.one_right W
    | insert a s ha ih =>
        have hcomp : Lp.multiplicationOperator (E := K)
            (ContinuousMap.toLp (E := ℂ) ∞ volume ℂ (partialCoordProd n (insert a s))) =
            torusShiftPow a (n a) ∘L Lp.multiplicationOperator (E := K)
              (ContinuousMap.toLp (E := ℂ) ∞ volume ℂ (partialCoordProd n s)) := by
          rw [torusShiftPow_def, Lp.multiplicationOperator_comp_multiplicationOperator]
          congr 1
          apply Lp.ext
          filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) volume
              (partialCoordProd n (insert a s)),
            Lp.coeFn_mul (coordCharPowLp a (n a))
              (ContinuousMap.toLp (E := ℂ) ∞ volume ℂ (partialCoordProd n s)),
            coeFn_coordCharPowLp a (n a),
            ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) volume (partialCoordProd n s)]
            with z h1 h2 h3 h4
          rw [h1, h2, Pi.mul_apply, h3, h4]
          simp [partialCoordProd, Finset.prod_insert ha]
        rw [hcomp, ← ContinuousLinearMap.mul_def]
        exact (commute_torusShiftPow_of_commute hW a (n a)).mul_right ih
  have huniv : mFourierVolLp (d := d) ∞ n =
      ContinuousMap.toLp (E := ℂ) ∞ volume ℂ (partialCoordProd n Finset.univ) := rfl
  rw [huniv]
  exact hprod Finset.univ

private theorem apply_mFourierVolLp_of_commute_torusShift
    {W : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    (hW : ∀ i : d, Commute W (torusShift i)) (n : d → ℤ) :
    W (mFourierVolLp 2 n) = mFourierVolLp ∞ n • W (mFourierVolLp 2 0) := by
  have hm0 : mFourierVolLp (d := d) 2 n =
      Lp.multiplicationOperator (E := ℂ) (mFourierVolLp ∞ n) (mFourierVolLp 2 0) := by
    apply Lp.ext
    filter_upwards [coeFn_mFourierVolLp (d := d) 2 n,
      Lp.multiplicationOperator_ae (E := ℂ) (mFourierVolLp ∞ n) (mFourierVolLp 2 0),
      coeFn_mFourierVolLp (d := d) ∞ n, coeFn_mFourierVolLp (d := d) 2 0] with z hn hmul hinf h0
    rw [hn, hmul, hinf, h0, mFourier_zero, one_apply, smul_eq_mul, mul_one]
  rw [hm0, ← mul_apply_eq_comp,
    (multiplicationOperator_mFourierVolLp_commute hW n).eq, mul_apply_eq_comp,
    Lp.multiplicationOperator_apply]

private theorem coeFn_apply_span_mFourier_of_commute
    {W : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    (hW : ∀ i : d, Commute W (torusShift i))
    {q : C(UnitAddTorus d, ℂ)} (hq : q ∈ Submodule.span ℂ (Set.range (mFourier (d := d)))) :
    ⇑(W (ContinuousMap.toLp (E := ℂ) 2 volume ℂ q)) =ᵐ[volume]
      ⇑(W (mFourierVolLp 2 0)) * ⇑q := by
  induction hq using Submodule.span_induction with
  | mem _ hx =>
      obtain ⟨n, rfl⟩ := hx
      rw [show ContinuousMap.toLp (E := ℂ) 2 volume ℂ (mFourier n) = mFourierVolLp 2 n from rfl,
        apply_mFourierVolLp_of_commute_torusShift hW n]
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (mFourierVolLp (d := d) ∞ n) (W (mFourierVolLp 2 0)),
        coeFn_mFourierVolLp (d := d) ∞ n] with z hs hm
      rw [hs, Pi.smul_apply', hm, smul_eq_mul, Pi.mul_apply, mul_comm]
  | zero =>
      rw [map_zero, map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus d))] with z hz
      rw [hz, Pi.zero_apply, Pi.mul_apply, zero_apply, mul_zero]
  | add q r _ _ hq hr =>
      rw [map_add, map_add]
      filter_upwards [Lp.coeFn_add (W (ContinuousMap.toLp 2 volume ℂ q))
          (W (ContinuousMap.toLp 2 volume ℂ r)), hq, hr] with z hadd hqz hrz
      simp only [hadd, Pi.add_apply, hqz, hrz, Pi.mul_apply, add_apply]
      ring
  | smul c q _ hq =>
      rw [map_smul, map_smul]
      filter_upwards [Lp.coeFn_smul c (W (ContinuousMap.toLp 2 volume ℂ q)), hq] with z hsm hqz
      simp only [hsm, Pi.smul_apply, hqz, Pi.mul_apply, smul_apply, smul_eq_mul]
      ring

/-- **Multivariate Laurent commutant theorem**: a bounded operator on `L²(𝕋ᵈ)` commutes with every
coordinate bilateral shift `torusShift i` iff it is multiplication by an essentially bounded symbol
`a ∈ L∞(𝕋ᵈ)`. -/
theorem commute_torusShift_iff_exists_multiplicationOperator
    (W : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    (∀ i : d, Commute W (torusShift i)) ↔
      ∃ a : Lp ℂ ∞ (volume : Measure (UnitAddTorus d)), W = Lp.multiplicationOperator a := by
  refine ⟨fun hW ↦ ?_, fun ⟨a, ha⟩ i ↦ ha ▸ Lp.commute_multiplicationOperator a (coordCharLp i)⟩
  set b : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) := W (mFourierVolLp 2 0)
  have hb_norm : eLpNorm (⇑b) ∞ (volume : Measure (UnitAddTorus d)) ≤ ‖W‖ₑ := by
    refine eLpNorm_top_le_of_dense_of_eLpNorm_mul_le (p := 2)
      (D := (Submodule.span ℂ (Set.range (mFourierVolLp (d := d) 2)) : Set _))
      (dense_iff_topologicalClosure_eq_top.mpr span_mFourierVolLp_closure_eq_top)
      fun f hf ↦ ?_
    have hmem : ∀ g ∈ Submodule.span ℂ (Set.range (mFourierVolLp (d := d) 2)),
        ∃ q ∈ Submodule.span ℂ (Set.range (mFourier (d := d))),
          g = ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ q := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem _ hx =>
          obtain ⟨n, rfl⟩ := hx
          exact ⟨mFourier n, Submodule.subset_span ⟨n, rfl⟩, rfl⟩
      | zero => exact ⟨0, Submodule.zero_mem _, (map_zero _).symm⟩
      | add _ _ _ _ h1 h2 =>
          obtain ⟨q₁, hq₁, rfl⟩ := h1
          obtain ⟨q₂, hq₂, rfl⟩ := h2
          exact ⟨q₁ + q₂, Submodule.add_mem _ hq₁ hq₂, (map_add _ _ _).symm⟩
      | smul c _ _ h1 =>
          obtain ⟨q₁, hq₁, rfl⟩ := h1
          exact ⟨c • q₁, Submodule.smul_mem _ c hq₁, (map_smul _ _ _).symm⟩
    obtain ⟨q, hq, rfl⟩ := hmem f hf
    have hae := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
      (volume : Measure (UnitAddTorus d)) q
    have hWq := coeFn_apply_span_mFourier_of_commute hW hq
    calc eLpNorm (⇑b * ⇑(ContinuousMap.toLp (E := ℂ) 2 volume ℂ q)) 2 volume
        = eLpNorm (⇑b * ⇑q) 2 volume := by
            refine eLpNorm_congr_ae ?_
            filter_upwards [hae] with z hz
            simp only [Pi.mul_apply, hz]
      _ = eLpNorm (⇑(W (ContinuousMap.toLp (E := ℂ) 2 volume ℂ q))) 2 volume :=
            (eLpNorm_congr_ae hWq).symm
      _ = ‖W (ContinuousMap.toLp (E := ℂ) 2 volume ℂ q)‖ₑ := (MeasureTheory.Lp.eNorm_def _).symm
      _ ≤ ‖W‖ₑ * ‖ContinuousMap.toLp (E := ℂ) 2 volume ℂ q‖ₑ := W.le_opENorm _
      _ = ‖W‖ₑ * eLpNorm (⇑(ContinuousMap.toLp (E := ℂ) 2 volume ℂ q)) 2 volume := by
            rw [MeasureTheory.Lp.eNorm_def]
  have hb_mem : MemLp (⇑b) ∞ (volume : Measure (UnitAddTorus d)) :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr (hb_norm.trans_lt eNorm_lt_top)
  refine ⟨hb_mem.toLp b, ContinuousLinearMap.ext_on
    (dense_iff_topologicalClosure_eq_top.mpr span_mFourierVolLp_closure_eq_top) ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [apply_mFourierVolLp_of_commute_torusShift hW n, Lp.multiplicationOperator_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (mFourierVolLp (d := d) ∞ n) b,
    Lp.coeFn_lpSMul (r := 2) (hb_mem.toLp b) (mFourierVolLp (d := d) 2 n),
    hb_mem.coeFn_toLp, coeFn_mFourierVolLp (d := d) ∞ n,
    coeFn_mFourierVolLp (d := d) 2 n] with z h1 h2 hbx hinf h2n
  rw [h1, h2, Pi.smul_apply', Pi.smul_apply', hbx, hinf, h2n, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The closed subspace `χ_E L²(𝕋ᵈ)` consisting of functions supported in `E`. -/
def indicatorSubmodule (E : Set (UnitAddTorus d)) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus d))) where
  carrier := {f | ∀ᵐ z ∂volume, z ∉ E → f z = 0}
  add_mem' {f g} hf hg := by
    change ∀ᵐ z ∂(volume : Measure (UnitAddTorus d)), z ∉ E → (f + g) z = 0
    filter_upwards [Lp.coeFn_add f g, hf, hg] with z hadd hfz hgz hz
    rw [hadd, Pi.add_apply, hfz hz, hgz hz, add_zero]
  zero_mem' := by
    change ∀ᵐ z ∂(volume : Measure (UnitAddTorus d)), z ∉ E → (0 : Lp ℂ 2 volume) z = 0
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus d))] with z h0 _
    exact h0
  smul_mem' c {f} hf := by
    change ∀ᵐ z ∂(volume : Measure (UnitAddTorus d)), z ∉ E → (c • f) z = 0
    filter_upwards [Lp.coeFn_smul c f, hf] with z hsm hfz hz
    rw [hsm, Pi.smul_apply, hfz hz, smul_zero]

@[simp]
theorem mem_indicatorSubmodule_iff (E : Set (UnitAddTorus d))
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    f ∈ indicatorSubmodule E ↔ ∀ᵐ z ∂volume, z ∉ E → f z = 0 := Iff.rfl

/-- `indicatorSubmodule E` is closed in `L²(𝕋ᵈ)` for any subset `E`. -/
theorem isClosed_indicatorSubmodule (E : Set (UnitAddTorus d)) :
    IsClosed (indicatorSubmodule E : Set (Lp ℂ 2 (volume : Measure (UnitAddTorus d)))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f x hf hfx
  rw [SetLike.mem_coe, mem_indicatorSubmodule_iff]
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' f x).mp hfx)).exists_seq_tendsto_ae
  have hfn : ∀ᵐ z ∂volume, ∀ k : ℕ, z ∉ E → f (ns k) z = 0 :=
    ae_all_iff.mpr fun k ↦ hf (ns k)
  filter_upwards [hae, hfn] with z hlim hkz hz
  have hconst : Tendsto (fun k : ℕ ↦ f (ns k) z) atTop (nhds 0) :=
    tendsto_const_nhds.congr fun k ↦ (hkz k hz).symm
  exact tendsto_nhds_unique hlim hconst

/-- `indicatorSubmodule E` is complete as a closed submodule of `L²(𝕋ᵈ)`. -/
instance instCompleteSpaceIndicatorSubmodule (E : Set (UnitAddTorus d)) :
    CompleteSpace (indicatorSubmodule E) :=
  (isClosed_indicatorSubmodule E).completeSpace_coe

/-- Every `indicatorSubmodule E` reduces each coordinate bilateral shift `torusShift i`. -/
theorem isReducing_torusShift_indicatorSubmodule (E : Set (UnitAddTorus d)) (i : d) :
    (indicatorSubmodule E).IsReducing (torusShift (K := ℂ) i : Module.End ℂ _) := by
  rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
  refine ⟨(Module.End.mem_invtSubmodule _).mpr fun f hf ↦ ?_,
    (Module.End.mem_invtSubmodule _).mpr fun f hf ↦ ?_⟩
  · change torusShift (K := ℂ) i f ∈ indicatorSubmodule E
    rw [mem_indicatorSubmodule_iff]
    rw [mem_indicatorSubmodule_iff] at hf
    filter_upwards [torusShift_ae (K := ℂ) i f, hf] with z hz hfz hnot
    rw [hz, hfz hnot, smul_zero]
  · change (torusShift (K := ℂ) i).adjoint f ∈ indicatorSubmodule E
    rw [mem_indicatorSubmodule_iff, adjoint_torusShift]
    rw [mem_indicatorSubmodule_iff] at hf
    filter_upwards [torusShiftPow_ae (K := ℂ) i (-1) f, hf] with z hz hfz hnot
    rw [hz, hfz hnot, smul_zero]

/-- **Gathage–Mandrekar reducing subspace theorem**: a closed subspace of `L²(𝕋ᵈ)` reduces every
coordinate shift `torusShift i` iff it equals `χ_E L²(𝕋ᵈ)` for a measurable set `E ⊆ 𝕋ᵈ`. -/
theorem isReducing_torusShift_iff_exists_measurableSet
    (M : Submodule ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus d)))) [CompleteSpace M] :
    (∀ i : d, M.IsReducing (torusShift (K := ℂ) i : Module.End ℂ _)) ↔
      ∃ E : Set (UnitAddTorus d), MeasurableSet E ∧ M = indicatorSubmodule E := by
  constructor
  · intro hM
    have hcomm : ∀ i : d, Commute M.starProjection (torusShift (K := ℂ) i) := fun i ↦
      (Submodule.isReducing_coe_iff_commute_starProjection (U := M)).mp (hM i)
    obtain ⟨a, ha⟩ :=
      (commute_torusShift_iff_exists_multiplicationOperator M.starProjection).mp hcomm
    have hidem : a * a = a := by
      have hcomp := (isIdempotentElem_starProjection M).eq
      rw [ha, ContinuousLinearMap.mul_def,
        Lp.multiplicationOperator_comp_multiplicationOperator] at hcomp
      have h1 := congrArg (fun T : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume ↦
        T (Lp.const 2 volume (1 : ℂ))) hcomp
      apply Lp.ext
      filter_upwards [Lp.multiplicationOperator_ae (a * a) (Lp.const 2 volume (1 : ℂ)),
        Lp.multiplicationOperator_ae a (Lp.const 2 volume (1 : ℂ)),
        Lp.coeFn_const (p := 2) (μ := (volume : Measure (UnitAddTorus d))) (c := (1 : ℂ))]
        with z h1' h2' hc
      simpa only [h1', h2', hc, Function.const_apply, smul_eq_mul, mul_one] using
        congrArg (fun f : Lp ℂ 2 volume ↦ (f : UnitAddTorus d → ℂ) z) h1
    have hbool : ∀ᵐ z ∂(volume : Measure (UnitAddTorus d)), a z = 0 ∨ a z = 1 := by
      filter_upwards [Lp.coeFn_mul a a] with z hz
      have hsq := congrArg (fun f : Lp ℂ ∞ volume ↦ (f : UnitAddTorus d → ℂ) z) hidem
      change (a * a) z = a z at hsq
      rw [hz, Pi.mul_apply] at hsq
      have hfactor : a z * (a z - 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfactor with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    let a' : UnitAddTorus d → ℂ := (Lp.aestronglyMeasurable a).mk a
    have ha_ae : (a : UnitAddTorus d → ℂ) =ᵐ[volume] a' := (Lp.aestronglyMeasurable a).ae_eq_mk
    let E : Set (UnitAddTorus d) := {z | a' z = 1}
    have hE : MeasurableSet E :=
      ((Lp.aestronglyMeasurable a).stronglyMeasurable_mk.measurable)
        (measurableSet_singleton (1 : ℂ))
    refine ⟨E, hE, le_antisymm ?_ ?_⟩
    · intro f hf
      rw [mem_indicatorSubmodule_iff]
      have hPf : M.starProjection f = f := Submodule.starProjection_eq_self_iff.mpr hf
      filter_upwards [Lp.multiplicationOperator_ae a f, ha_ae, hbool] with z hzf haz h01 hnot
      rw [← ha, hPf] at hzf
      have ha'ne : a' z ≠ 1 := hnot
      have ha0 : a z = 0 := h01.resolve_right fun h1 ↦ ha'ne (haz.symm.trans h1)
      rw [hzf, ha0, zero_smul]
    · intro f hf
      rw [mem_indicatorSubmodule_iff] at hf
      rw [← Submodule.starProjection_eq_self_iff]
      apply Lp.ext
      filter_upwards [Lp.multiplicationOperator_ae a f, ha_ae, hf] with z hzf haz hfz
      rw [← ha] at hzf
      rw [hzf]
      by_cases hzE : z ∈ E
      · have ha1 : a z = 1 := haz.trans hzE
        rw [ha1, one_smul]
      · rw [hfz hzE, smul_zero]
  · rintro ⟨E, _, rfl⟩ i
    exact isReducing_torusShift_indicatorSubmodule E i

/-- Two measurable subsets `E, F ⊆ 𝕋ᵈ` yield the same reducing subspace `χ_E L²(𝕋ᵈ)` iff their
symmetric difference is null. -/
theorem indicatorSubmodule_eq_iff_ae_symmDiff {E F : Set (UnitAddTorus d)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    indicatorSubmodule E = indicatorSubmodule F ↔ volume (symmDiff E F) = 0 := by
  have hfinE : (volume : Measure (UnitAddTorus d)) E ≠ ∞ := measure_ne_top volume E
  have hfinF : (volume : Measure (UnitAddTorus d)) F ≠ ∞ := measure_ne_top volume F
  constructor
  · intro hEF
    let fE : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) := indicatorConstLp 2 hE hfinE (1 : ℂ)
    let fF : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) := indicatorConstLp 2 hF hfinF (1 : ℂ)
    have hfE_mem : fE ∈ indicatorSubmodule F := by
      rw [← hEF, mem_indicatorSubmodule_iff]
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hfinE) (c := (1 : ℂ))]
        with z hz hnot
      rw [hz, Set.indicator_of_notMem hnot]
    have hfF_mem : fF ∈ indicatorSubmodule E := by
      rw [hEF, mem_indicatorSubmodule_iff]
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hF) (hμs := hfinF) (c := (1 : ℂ))]
        with z hz hnot
      rw [hz, Set.indicator_of_notMem hnot]
    rw [mem_indicatorSubmodule_iff] at hfE_mem hfF_mem
    have hae : ∀ᵐ z ∂(volume : Measure (UnitAddTorus d)), z ∉ symmDiff E F := by
      filter_upwards [hfE_mem, hfF_mem,
        indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hfinE) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (hs := hF) (hμs := hfinF) (c := (1 : ℂ))]
        with z hEF' hFE' h1E h1F
      rw [Set.mem_symmDiff]
      rintro (⟨hzE, hzF⟩ | ⟨hzF, hzE⟩)
      · have h0 := hEF' hzF
        rw [h1E, Set.indicator_of_mem hzE] at h0
        exact one_ne_zero h0
      · have h0 := hFE' hzE
        rw [h1F, Set.indicator_of_mem hzF] at h0
        exact one_ne_zero h0
    simpa only [Classical.not_not, Set.ofPred_mem_eq] using ae_iff.mp hae
  · intro hnull
    have hae : ∀ᵐ z ∂(volume : Measure (UnitAddTorus d)), z ∉ symmDiff E F :=
      ae_iff.mpr (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using hnull)
    ext f
    rw [mem_indicatorSubmodule_iff, mem_indicatorSubmodule_iff]
    constructor <;> intro hf
    · filter_upwards [hf, hae] with z hfz hsym hnotF
      have hnotE : z ∉ E := fun hzE ↦ hsym (Set.mem_symmDiff.mpr (Or.inl ⟨hzE, hnotF⟩))
      exact hfz hnotE
    · filter_upwards [hf, hae] with z hfz hsym hnotE
      have hnotF : z ∉ F := fun hzF ↦ hsym (Set.mem_symmDiff.mpr (Or.inr ⟨hzF, hnotE⟩))
      exact hfz hnotF

/-- Specialization of the Gathage–Mandrekar theorem to `L²(𝕋²)`: a closed subspace reduces
`torusShift 0` and `torusShift 1` iff it has the form `χ_E L²(𝕋²)` for a measurable `E ⊆ 𝕋²`. -/
theorem isReducing_finTwo_torusShift_iff
    (M : Submodule ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))))) [CompleteSpace M] :
    M.IsReducing (torusShift (d := Fin 2) (K := ℂ) 0) ∧
        M.IsReducing (torusShift (d := Fin 2) (K := ℂ) 1) ↔
      ∃ E : Set (UnitAddTorus (Fin 2)), MeasurableSet E ∧ M = indicatorSubmodule E :=
  Fin.forall_fin_two.symm.trans (isReducing_torusShift_iff_exists_measurableSet M)

end GathageMandrekar

end UnitAddTorus
