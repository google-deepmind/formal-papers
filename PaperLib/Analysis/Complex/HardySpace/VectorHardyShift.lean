/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.VectorHardy
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Vector-Valued Bilateral Shifts, Pointwise Hardy Shifts, and Iterated Hilbert Bases

Extends `PaperLib.Analysis.Complex.HardySpace.VectorHardy` with:

1. Coordinate-free bilateral multiplication shifts `VectorHardy.bilateralShift` and
   `VectorHardy.bilateralShiftPow` on $L^2(\mathbb{T}; K)$, together with their unitarity,
   constant inclusion `constCircleLp`, and shift-orbit Hilbert basis
   `VectorHardy.bilateralShiftHilbertBasis` $\{U^k b_i\}$ (with no separability assumption on $K$).
2. Scalar-projection and Hilbert-basis characterizations of `VectorHardy.hardySubmodule K`
   ($H^2(\mathbb{T}; K)$), the constant inclusion `VectorHardy.constHardyLp`, and the unilateral
   shift-orbit Hilbert basis `VectorHardy.hardyShiftHilbertBasis` $\{S^j b_i\}$.
3. The pointwise unilateral shift `VectorHardy.pointwiseShift` ($\widehat{S}$) on
   $L^2(\mathbb{T}; H^2(\mathbb{T}; K))$ and the double shift-orbit Hilbert basis
   `VectorHardy.pointwiseShiftHilbertBasis` $\{U^k \widehat{S}^j b_i\}$.
4. Compatibility of `VectorHardy.hardySpaceComplexEquiv` with `hardyShift` and `constHardyLp`,
   pointwise $L^2$ congruence `VectorHardy.compLpEquiv`, the singleton equivalence
   `VectorHardy.lpUniqueEquiv`, and separability of Hilbert spaces admitting countable Hilbert
   bases.

All results are proved under standard Lean axioms.

## Main declarations

* `VectorHardy.bilateralShiftPow`, `VectorHardy.bilateralShift`,
  `VectorHardy.isometry_bilateralShiftPow`, `VectorHardy.isometry_bilateralShift`,
  `VectorHardy.isUnit_bilateralShiftPow`, `VectorHardy.isUnit_bilateralShift`,
  `VectorHardy.zpow_isUnit_bilateralShift`, `VectorHardy.adjoint_bilateralShiftPow`,
  `VectorHardy.adjoint_bilateralShift`, `VectorHardy.constCircleLp`,
  `VectorHardy.bilateralShiftHilbertBasis`.
* `VectorHardy.mem_hardySubmodule_iff_forall_inner`,
  `VectorHardy.mem_hardySubmodule_iff_hilbertBasis`,
  `VectorHardy.bilateralShiftPow_natCast_mem_hardySubmodule`,
  `VectorHardy.constCircleLp_mem_hardySubmodule`, `VectorHardy.coe_hardyShift_pow_apply`,
  `VectorHardy.constHardyLp`, `VectorHardy.hardyShiftHilbertBasis`.
* `VectorHardy.pointwiseShift`, `VectorHardy.isometry_pointwiseShift`,
  `VectorHardy.commute_bilateralShiftPow_pointwiseShift`,
  `VectorHardy.commute_bilateralShift_pointwiseShift`, `VectorHardy.pointwiseShift_pow`,
  `VectorHardy.adjoint_pointwiseShift`, `VectorHardy.constHardyCircleLp`,
  `VectorHardy.pointwiseShiftHilbertBasis`.
* `VectorHardy.hardySpaceComplexEquiv_hardyShift`,
  `VectorHardy.hardySpaceComplexEquiv_constHardyLp`, `VectorHardy.compLpEquiv`,
  `VectorHardy.lpHardySpaceComplexEquiv`, `VectorHardy.lpUniqueEquiv`,
  `VectorHardy.separableSpace_of_hilbertBasis`, `VectorHardy.separableSpace_scalarHardySpace`,
  `VectorHardy.separableSpace_vectorHardySpace`, `VectorHardy.separableSpace_lp_circle`,
  `VectorHardy.separableSpace_lp_two`.

## Formalization Notes

None.

## References

* A. Aguilera, C. Cabrelli, D. Carbajal, V. Paternostro, *Frames by orbits of two operators that
  commute*, arXiv:2206.11660 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Submodule
open TauCeti hiding hardySubmodule HardySpace
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace VectorHardy

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

/-! ### 1. Bilateral Shifts and Fourier-Shift Hilbert Basis on `L²(𝕋, K)` -/

section BilateralShift

variable {K : Type*}

private theorem fourierLp_inf_mul (m n : ℤ) :
    AddCircle.fourierLp (T := 1) ∞ m * AddCircle.fourierLp (T := 1) ∞ n =
      AddCircle.fourierLp (T := 1) ∞ (m + n) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (AddCircle.fourierLp (T := 1) ∞ m)
      (AddCircle.fourierLp (T := 1) ∞ n),
    AddCircle.coeFn_fourierLp (T := 1) ∞ m, AddCircle.coeFn_fourierLp (T := 1) ∞ n,
    AddCircle.coeFn_fourierLp (T := 1) ∞ (m + n)] with t hmul hm hn hmn
  rw [hmul, Pi.mul_apply, hm, hn, hmn, AddCircle.fourier_add]

private theorem fourierLp_inf_zero :
    AddCircle.fourierLp (T := 1) ∞ 0 = Lp.const ∞ μT (1 : ℂ) := by
  apply Lp.ext
  filter_upwards [AddCircle.coeFn_fourierLp (T := 1) ∞ 0,
    Lp.coeFn_const (p := ∞) (μ := μT) (c := (1 : ℂ))] with t h0 hc
  rw [h0, hc, AddCircle.fourier_zero, Function.const_apply]

variable [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Multiplication by the `k`-th Fourier monomial `t ↦ e^{2πikt}` on `L²(𝕋, K)`. -/
def bilateralShiftPow (k : ℤ) :
    Lp K 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
      Lp K 2 (AddCircle.haarAddCircle (T := 1)) :=
  Lp.multiplicationOperator (E := K) (AddCircle.fourierLp (T := 1) ∞ k)

/-- The bilateral shift `(U f)(t) = e^{2πit} f(t)` on `L²(𝕋, K)`. -/
def bilateralShift :
    Lp K 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
      Lp K 2 (AddCircle.haarAddCircle (T := 1)) :=
  Lp.multiplicationOperator (E := K) (AddCircle.fourierLp (T := 1) ∞ 1)

/-- Definitional unfolding of `VectorHardy.bilateralShift`. -/
theorem bilateralShift_def :
    (bilateralShift (K := K)) =
      Lp.multiplicationOperator (E := K) (AddCircle.fourierLp (T := 1) ∞ 1) := by
  rfl

/-- Definitional unfolding of `VectorHardy.bilateralShiftPow`. -/
theorem bilateralShiftPow_def (k : ℤ) :
    (bilateralShiftPow (K := K) k) =
      Lp.multiplicationOperator (E := K) (AddCircle.fourierLp (T := 1) ∞ k) := by
  rfl

@[simp]
theorem bilateralShiftPow_zero : bilateralShiftPow (K := K) 0 = 1 := by
  rw [bilateralShiftPow_def, fourierLp_inf_zero, Lp.multiplicationOperator_const]
  simp [ContinuousLinearMap.one_def]

@[simp]
theorem bilateralShiftPow_one : bilateralShiftPow (K := K) 1 = bilateralShift := by rfl

/-- Exponent additivity for `bilateralShiftPow`. -/
theorem bilateralShiftPow_comp_bilateralShiftPow (m n : ℤ) :
    bilateralShiftPow (K := K) m ∘L bilateralShiftPow n = bilateralShiftPow (m + n) := by
  rw [bilateralShiftPow_def, bilateralShiftPow_def, bilateralShiftPow_def,
    Lp.multiplicationOperator_comp_multiplicationOperator, fourierLp_inf_mul]

/-- Compatibility of `bilateralShiftPow` with natural-number operator powers. -/
theorem bilateralShiftPow_natCast (m : ℕ) :
    bilateralShiftPow (K := K) (m : ℤ) = bilateralShift ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ, add_comm, ← bilateralShiftPow_comp_bilateralShiftPow,
        ← bilateralShiftPow_one, ih, pow_succ']
      rfl

/-- Almost-everywhere evaluation formula for `bilateralShiftPow`. -/
theorem bilateralShiftPow_ae (k : ℤ) (f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) :
    (bilateralShiftPow (K := K) k f : UnitAddCircle → K) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ AddCircle.fourier (T := (1 : ℝ)) k t • f t := by
  filter_upwards [Lp.multiplicationOperator_ae (AddCircle.fourierLp (T := 1) ∞ k) f,
    AddCircle.coeFn_fourierLp (T := 1) ∞ k] with t hmul hf
  rw [bilateralShiftPow_def, hmul, hf]

/-- Almost-everywhere evaluation formula for `bilateralShift`. -/
theorem bilateralShift_ae (f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) :
    (bilateralShift (K := K) f : UnitAddCircle → K) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ AddCircle.fourier (T := (1 : ℝ)) 1 t • f t :=
  bilateralShiftPow_ae 1 f

@[simp]
theorem norm_bilateralShiftPow_apply (k : ℤ) (f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) :
    ‖bilateralShiftPow (K := K) k f‖ = ‖f‖ := by
  rw [bilateralShiftPow_def]
  exact Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
    (ae_norm_fourierLp_eq_one ∞ k) f

@[simp]
theorem norm_bilateralShift_apply (f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) :
    ‖bilateralShift (K := K) f‖ = ‖f‖ :=
  norm_bilateralShiftPow_apply 1 f

/-- Each integer power `bilateralShiftPow k` on `L²(𝕋, K)` is a linear isometry. -/
theorem isometry_bilateralShiftPow (k : ℤ) : Isometry (bilateralShiftPow (K := K) k) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_bilateralShiftPow_apply k)

/-- The bilateral shift `bilateralShift` on `L²(𝕋, K)` is a linear isometry. -/
theorem isometry_bilateralShift : Isometry (bilateralShift (K := K)) :=
  isometry_bilateralShiftPow 1

/-- Any two powers of the bilateral shift commute. -/
theorem commute_bilateralShiftPow (m n : ℤ) :
    Commute (bilateralShiftPow (K := K) m) (bilateralShiftPow n) := by
  rw [bilateralShiftPow_def, bilateralShiftPow_def]
  exact Lp.commute_multiplicationOperator _ _

/-- `bilateralShiftPow k` is boundedly invertible, with inverse `bilateralShiftPow (-k)`. -/
theorem isUnit_bilateralShiftPow (k : ℤ) : IsUnit (bilateralShiftPow (K := K) k) := by
  refine ⟨⟨bilateralShiftPow k, bilateralShiftPow (-k), ?_, ?_⟩, rfl⟩
  · rw [ContinuousLinearMap.mul_def, bilateralShiftPow_comp_bilateralShiftPow, add_neg_cancel,
      bilateralShiftPow_zero]
  · rw [ContinuousLinearMap.mul_def, bilateralShiftPow_comp_bilateralShiftPow, neg_add_cancel,
      bilateralShiftPow_zero]

/-- The bilateral shift `bilateralShift` on `L²(𝕋, K)` is a bounded unit. -/
theorem isUnit_bilateralShift : IsUnit (bilateralShift (K := K)) :=
  isUnit_bilateralShiftPow 1

@[simp]
theorem zpow_isUnit_bilateralShift (k : ℤ) :
    (((isUnit_bilateralShift (K := K)).unit ^ k : _) :
      Lp K 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
        Lp K 2 (AddCircle.haarAddCircle (T := 1))) = bilateralShiftPow k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
      rw [zpow_add, Units.val_mul, ih]
      simp only [zpow_one, IsUnit.unit_spec, ContinuousLinearMap.mul_def]
      exact bilateralShiftPow_comp_bilateralShiftPow m 1
  | pred m ih =>
      rw [sub_eq_add_neg, zpow_add, Units.val_mul, ih]
      simp only [zpow_neg_one, ContinuousLinearMap.mul_def]
      set u := (isUnit_bilateralShift (K := K)).unit
      have hinv : (↑(u⁻¹) : Lp K 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
          Lp K 2 (AddCircle.haarAddCircle (T := 1))) = bilateralShiftPow (-1) := by
        apply ContinuousLinearMap.ext fun f ↦ ?_
        have hu : (u : Lp K 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
            Lp K 2 (AddCircle.haarAddCircle (T := 1))) = bilateralShift := rfl
        have hmul : (bilateralShift (K := K)) ((↑(u⁻¹) : _ →L[ℂ] _) f) =
            bilateralShift (bilateralShiftPow (-1) f) := by
          rw [← hu, ← mul_apply_eq_comp, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, one_apply_eq_self, hu, ← ContinuousLinearMap.comp_apply,
            ← bilateralShiftPow_one, bilateralShiftPow_comp_bilateralShiftPow, add_neg_cancel,
            bilateralShiftPow_zero, one_apply_eq_self]
        exact isometry_bilateralShift.injective hmul
      rw [hinv, bilateralShiftPow_comp_bilateralShiftPow]

/-- The isometric constant-function embedding `K →L[ℂ] L²(𝕋, K)`. -/
def constCircleLp : K →L[ℂ] Lp K 2 (AddCircle.haarAddCircle (T := 1)) :=
  Lp.constL 2 (AddCircle.haarAddCircle (T := 1)) ℂ

/-- Definitional unfolding of `VectorHardy.constCircleLp`. -/
theorem constCircleLp_def :
    (constCircleLp (K := K)) = Lp.constL 2 (AddCircle.haarAddCircle (T := 1)) ℂ := by rfl

theorem constCircleLp_apply (x : K) :
    constCircleLp x = Lp.const 2 (AddCircle.haarAddCircle (T := 1)) x := by rfl

@[simp]
theorem norm_constCircleLp (x : K) : ‖constCircleLp x‖ = ‖x‖ := by
  rw [constCircleLp_apply]
  simpa [MeasureTheory.probReal_univ] using Lp.norm_const'
    (μ := AddCircle.haarAddCircle (T := 1)) (p := 2) (c := x) (by norm_num) (by norm_num)

/-- Almost-everywhere evaluation of a constant function in `L²(𝕋, K)`. -/
theorem coeFn_constCircleLp (x : K) :
    (constCircleLp x : UnitAddCircle → K) =ᵐ[AddCircle.haarAddCircle (T := 1)] fun _ ↦ x :=
  Lp.coeFn_const 2 (AddCircle.haarAddCircle (T := 1)) x

end BilateralShift

section BilateralHilbert

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private def circleLpMode {ι : Type*} (b : HilbertBasis ι ℂ K) (k : ℤ) (i : ι) :
    Lp K 2 μT :=
  bilateralShiftPow k (constCircleLp (b i))

private theorem circleLpMode_ae {ι : Type*} (b : HilbertBasis ι ℂ K) (k : ℤ) (i : ι) :
    (circleLpMode b k i : UnitAddCircle → K) =ᵐ[μT]
      fun t ↦ AddCircle.fourier (T := (1 : ℝ)) k t • b i := by
  filter_upwards [bilateralShiftPow_ae k (constCircleLp (b i)), coeFn_constCircleLp (b i)]
    with t ht hc
  rw [circleLpMode, ht, hc]

private theorem orthonormal_circleLpMode {ι : Type*} (b : HilbertBasis ι ℂ K) :
    Orthonormal ℂ (fun p : ℤ × ι ↦ circleLpMode b p.1 p.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨m, i⟩ ⟨n, j⟩
  have hint : ⟪circleLpMode b m i, circleLpMode b n j⟫_ℂ =
      ⟪AddCircle.fourierLp (T := 1) 2 m, AddCircle.fourierLp (T := 1) 2 n⟫_ℂ * ⟪b i, b j⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    calc ∫ t : UnitAddCircle, ⟪circleLpMode b m i t, circleLpMode b n j t⟫_ℂ ∂μT
        = ∫ t : UnitAddCircle,
            ⟪(AddCircle.fourierLp (T := 1) 2 m : UnitAddCircle → ℂ) t,
              (AddCircle.fourierLp (T := 1) 2 n : UnitAddCircle → ℂ) t⟫_ℂ * ⟪b i, b j⟫_ℂ ∂μT := by
            refine integral_congr_ae ?_
            filter_upwards [circleLpMode_ae b m i, circleLpMode_ae b n j,
              AddCircle.coeFn_fourierLp (T := 1) 2 m,
              AddCircle.coeFn_fourierLp (T := 1) 2 n] with t hm hn hfm hfn
            rw [hm, hn, hfm, hfn, inner_smul_left, inner_smul_right, RCLike.inner_apply]
            ring
      _ = (∫ t : UnitAddCircle,
            ⟪(AddCircle.fourierLp (T := 1) 2 m : UnitAddCircle → ℂ) t,
              (AddCircle.fourierLp (T := 1) 2 n : UnitAddCircle → ℂ) t⟫_ℂ ∂μT) * ⟪b i, b j⟫_ℂ :=
            integral_mul_const _ _
  rw [hint, orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := 1)) m n,
    orthonormal_iff_ite.mp b.orthonormal i j]
  by_cases hmn : m = n <;> by_cases hij : i = j <;> simp [hmn, hij]

private theorem inner_fourierLp_comp_innerSL {ι : Type*} (b : HilbertBasis ι ℂ K)
    (k : ℤ) (i : ι) (f : Lp K 2 μT) :
    ⟪AddCircle.fourierLp (T := 1) 2 k, (innerSL ℂ (b i)).compLpL 2 μT f⟫_ℂ =
      ⟪circleLpMode b k i, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [AddCircle.coeFn_fourierLp (T := 1) 2 k, (innerSL ℂ (b i)).coeFn_compLpL f,
    circleLpMode_ae b k i] with t hk hc ht
  rw [hk, hc, ht, innerSL_apply_apply, inner_smul_left, RCLike.inner_apply, mul_comm]

private theorem ae_inner_eq_zero_of_orthogonal_circleLpMode {ι : Type*} (b : HilbertBasis ι ℂ K)
    (f : Lp K 2 μT) (hf : ∀ k i, ⟪circleLpMode b k i, f⟫_ℂ = 0) (i : ι) :
    ∀ᵐ t ∂μT, ⟪b i, f t⟫_ℂ = 0 := by
  let g : Lp ℂ 2 μT := (innerSL ℂ (b i)).compLpL 2 μT f
  have hg_orth : g ∈ (Submodule.span ℂ (Set.range (AddCircle.fourierLp (T := 1) 2)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨k, rfl⟩ := hx
        rw [inner_fourierLp_comp_innerSL, hf k i]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul c _ _ h1 => rw [inner_smul_left, h1, mul_zero]
  have hbot : (Submodule.span ℂ (Set.range (AddCircle.fourierLp (T := 1) 2)))ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure, AddCircle.span_fourierLp_closure_eq_top (T := 1) (by simp),
      Submodule.top_orthogonal_eq_bot]
  rw [hbot, Submodule.mem_bot] at hg_orth
  have hzero : (g : UnitAddCircle → ℂ) =ᵐ[μT] 0 := hg_orth ▸ Lp.coeFn_zero ℂ 2 μT
  filter_upwards [hzero, (innerSL ℂ (b i)).coeFn_compLpL f] with t hz hcomp
  rw [← innerSL_apply_apply (𝕜 := ℂ), ← hcomp, hz, Pi.zero_apply]

private theorem eq_zero_of_orthogonal_circleLpMode {ι : Type*} (b : HilbertBasis ι ℂ K)
    (f : Lp K 2 μT) (hf : ∀ k i, ⟪circleLpMode b k i, f⟫_ℂ = 0) : f = 0 := by
  classical
  have hf_sm : StronglyMeasurable (f : UnitAddCircle → K) := Lp.stronglyMeasurable f
  obtain ⟨D, hDc, hDs⟩ := hf_sm.isSeparable_range
  let I₀ : Set ι := ⋃ y ∈ D, Function.support fun i ↦ ‖b.repr y i‖ ^ (2 : ℝ≥0∞).toReal
  have hI₀ : I₀.Countable := hDc.biUnion fun y _ ↦
    ((lp.memℓp (b.repr y)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).countable_support
  have h_ae_I₀ : ∀ᵐ t ∂μT, ∀ i ∈ I₀, ⟪b i, f t⟫_ℂ = 0 := by
    rw [ae_ball_iff hI₀]
    exact fun i _ ↦ ae_inner_eq_zero_of_orthogonal_circleLpMode b f hf i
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
  have hf_zero : (f : UnitAddCircle → K) =ᵐ[μT] 0 := by
    filter_upwards [h_ae_I₀] with t ht
    rw [Pi.zero_apply]
    refine b.repr.injective ?_
    rw [map_zero]
    ext i
    rw [b.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
    by_cases hi : i ∈ I₀
    · exact ht i hi
    · exact h_out (f t) i (hDs ⟨t, rfl⟩) hi
  exact Lp.ext (hf_zero.trans (Lp.coeFn_zero K 2 μT).symm)

variable [CompleteSpace K]

@[simp]
theorem adjoint_bilateralShiftPow (k : ℤ) :
    ContinuousLinearMap.adjoint (bilateralShiftPow (K := K) k) = bilateralShiftPow (-k) := by
  rw [bilateralShiftPow_def, bilateralShiftPow_def, Lp.adjoint_multiplicationOperator,
    star_fourierLp]

@[simp]
theorem adjoint_bilateralShift :
    ContinuousLinearMap.adjoint (bilateralShift (K := K)) = bilateralShiftPow (-1) :=
  adjoint_bilateralShiftPow 1

/-- Right-inverse unitary identity for `bilateralShift`. -/
theorem bilateralShift_comp_adjoint :
    bilateralShift (K := K) ∘L (bilateralShift (K := K)).adjoint = 1 := by
  rw [adjoint_bilateralShift, ← bilateralShiftPow_one, bilateralShiftPow_comp_bilateralShiftPow,
    add_neg_cancel, bilateralShiftPow_zero]

/-- Left-inverse unitary identity for `bilateralShift`. -/
theorem adjoint_comp_bilateralShift :
    (bilateralShift (K := K)).adjoint ∘L bilateralShift (K := K) = 1 := by
  rw [adjoint_bilateralShift, ← bilateralShiftPow_one, bilateralShiftPow_comp_bilateralShiftPow,
    neg_add_cancel, bilateralShiftPow_zero]

/-- **Shift-orbit Hilbert basis of `L²(𝕋, K)`**: for any Hilbert basis `{bᵢ}` of `K`, the vectors
`U^k bᵢ` (`k : ℤ`, `i : ι`) form a Hilbert basis of `L²(𝕋, K)`, with no separability hypothesis
on `K`. -/
def bilateralShiftHilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ K) :
    HilbertBasis (ℤ × ι) ℂ (Lp K 2 (AddCircle.haarAddCircle (T := 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_circleLpMode b) (by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine eq_zero_of_orthogonal_circleLpMode b f fun k i ↦ ?_
    exact (Submodule.mem_orthogonal _ _).mp hf _
      (Submodule.subset_span ⟨(k, i), rfl⟩))

@[simp]
theorem bilateralShiftHilbertBasis_apply {ι : Type*} (b : HilbertBasis ι ℂ K) (k : ℤ) (i : ι) :
    bilateralShiftHilbertBasis b (k, i) = bilateralShiftPow k (constCircleLp (b i)) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) (k, i)

end BilateralHilbert

/-! ### 2. Vector Hardy Bridges, Constant Inclusion, and Unilateral Shift Basis -/

section VectorHardyBridge

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Multiplying by `e_m` with `m ≥ 0` preserves `VectorHardy.hardySubmodule K`. -/
theorem bilateralShiftPow_natCast_mem_hardySubmodule (m : ℕ)
    {f : Lp K 2 (AddCircle.haarAddCircle (T := 1))} (hf : f ∈ hardySubmodule K) :
    bilateralShiftPow (m : ℤ) f ∈ hardySubmodule K := by
  rw [mem_hardySubmodule_iff] at hf ⊢
  intro n hn
  rw [bilateralShiftPow_def, fourierCoeff_fourierLp_smul]
  exact hf (n - m) (by omega)

/-- Every constant function `x ∈ K` belongs to `VectorHardy.hardySubmodule K`. -/
theorem constCircleLp_mem_hardySubmodule (x : K) :
    constCircleLp x ∈ hardySubmodule K := by
  rw [mem_hardySubmodule_iff]
  intro n hn
  rw [congrFun (AddCircle.fourierCoeff_congr_ae (coeFn_constCircleLp x)) n, AddCircle.fourierCoeff]
  by_cases hK : CompleteSpace K
  · have hfc :
        (∫ t : UnitAddCircle,
          AddCircle.fourier (T := (1 : ℝ)) (-n) t ∂AddCircle.haarAddCircle) = 0 := by
      simpa [AddCircle.fourierCoeff, smul_eq_mul, Pi.single_apply, ne_of_lt hn] using
        congrFun (AddCircle.fourierCoeff_fourier (T := 1) (0 : ℤ)) n
    rw [integral_smul_const, hfc, zero_smul]
  · exact MeasureTheory.integral_of_not_completeSpace hK

/-- Powers of `hardyShift` correspond to nonnegative integer powers of `bilateralShift`. -/
theorem coe_hardyShift_pow_apply (m : ℕ) (f : HardySpace K) :
    ((hardyShift ^ m) f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) =
      bilateralShiftPow (m : ℤ) (f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, coe_hardyShift_apply, ih,
        ← bilateralShiftPow_def 1, ← ContinuousLinearMap.comp_apply,
        bilateralShiftPow_comp_bilateralShiftPow, Nat.cast_succ, add_comm]

/-- The isometric embedding of constant vectors `K →L[ℂ] HardySpace K`. -/
def constHardyLp : K →L[ℂ] HardySpace K :=
  (constCircleLp (K := K)).codRestrict (hardySubmodule K) constCircleLp_mem_hardySubmodule

/-- Definitional unfolding of `VectorHardy.constHardyLp`. -/
theorem constHardyLp_def :
    (constHardyLp (K := K)) =
      (constCircleLp (K := K)).codRestrict (hardySubmodule K) constCircleLp_mem_hardySubmodule := by
  rfl

@[simp]
theorem coe_constHardyLp_apply (x : K) :
    (constHardyLp x : Lp K 2 (AddCircle.haarAddCircle (T := 1))) = constCircleLp x := by
  rfl

theorem norm_constHardyLp (x : K) : ‖constHardyLp x‖ = ‖x‖ := by
  rw [← Submodule.norm_coe, coe_constHardyLp_apply, norm_constCircleLp]

end VectorHardyBridge

section VectorHardyHilbert

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def hardyShiftMode {ι : Type*} (b : HilbertBasis ι ℂ K) (j : ℕ) (i : ι) :
    HardySpace K :=
  (hardyShift ^ j) (constHardyLp (b i))

private theorem fourierCoeff_comp_innerSL (u : K) (f : Lp K 2 μT) (n : ℤ) :
    AddCircle.fourierCoeff ((innerSL ℂ u).compLpL 2 μT f : UnitAddCircle → ℂ) n =
      ⟪u, AddCircle.fourierCoeff (f : UnitAddCircle → K) n⟫_ℂ := by
  rw [AddCircle.fourierCoeff_congr_ae ((innerSL ℂ u).coeFn_compLpL f)]
  exact (innerSL ℂ u).fourierCoeff_comp ((Lp.memLp f).integrable one_le_two) n

/-- Scalar-projection characterization of `VectorHardy.hardySubmodule K`: `f ∈ H²(𝕋, K)` iff
`⟪u, f(·)⟫ ∈ TauCeti.hardySubmodule` for every `u ∈ K`. -/
theorem mem_hardySubmodule_iff_forall_inner
    (f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) :
    f ∈ hardySubmodule K ↔
      ∀ u : K, (innerSL ℂ u).compLpL 2 (AddCircle.haarAddCircle (T := 1)) f ∈
        TauCeti.hardySubmodule := by
  rw [mem_hardySubmodule_iff]
  simp only [TauCeti.mem_hardySubmodule_iff, fourierCoeff_comp_innerSL]
  constructor
  · intro h u n hn
    rw [h n hn, inner_zero_right]
  · intro h n hn
    exact inner_self_eq_zero.mp (h (AddCircle.fourierCoeff (f : UnitAddCircle → K) n) n hn)

/-- Orthonormal-basis coordinate characterization of `VectorHardy.hardySubmodule K`:
`f ∈ H²(𝕋, K)` iff every coordinate function `⟪bᵢ, f(·)⟫` belongs to `TauCeti.hardySubmodule`. -/
theorem mem_hardySubmodule_iff_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ K)
    (f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) :
    f ∈ hardySubmodule K ↔
      ∀ i : ι, (innerSL ℂ (b i)).compLpL 2 (AddCircle.haarAddCircle (T := 1)) f ∈
        TauCeti.hardySubmodule := by
  rw [mem_hardySubmodule_iff]
  simp only [TauCeti.mem_hardySubmodule_iff, fourierCoeff_comp_innerSL]
  constructor
  · intro h i n hn
    rw [h n hn, inner_zero_right]
  · intro h n hn
    refine b.repr.injective ?_
    rw [map_zero]
    ext i
    rw [b.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
    exact h i n hn

private theorem coe_hardyShiftMode {ι : Type*} (b : HilbertBasis ι ℂ K) (j : ℕ) (i : ι) :
    (hardyShiftMode b j i : Lp K 2 μT) = bilateralShiftHilbertBasis b ((j : ℤ), i) := by
  rw [hardyShiftMode, coe_hardyShift_pow_apply, coe_constHardyLp_apply,
    bilateralShiftHilbertBasis_apply]

private theorem orthonormal_hardyShiftMode {ι : Type*} (b : HilbertBasis ι ℂ K) :
    Orthonormal ℂ (fun p : ℕ × ι ↦ hardyShiftMode b p.1 p.2) := by
  refine ((hardySubmodule K).subtypeₗᵢ.orthonormal_comp_iff).mp ?_
  have hcomp : ((hardySubmodule K).subtypeₗᵢ ∘ fun p : ℕ × ι ↦ hardyShiftMode b p.1 p.2) =
      (bilateralShiftHilbertBasis b) ∘ fun p : ℕ × ι ↦ ((p.1 : ℤ), p.2) := by
    funext p
    exact coe_hardyShiftMode b p.1 p.2
  rw [hcomp]
  have hinj : Function.Injective (fun p : ℕ × ι ↦ ((p.1 : ℤ), p.2)) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
    Prod.ext (Int.ofNat.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
  exact (bilateralShiftHilbertBasis b).orthonormal.comp _ hinj

/-- **Shift-orbit Hilbert basis of `H²(𝕋, K)`**: `{S^j bᵢ : j ∈ ℕ, i ∈ ι}` is a Hilbert basis
of `VectorHardy.HardySpace K`. -/
def hardyShiftHilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ K) :
    HilbertBasis (ℕ × ι) ℂ (HardySpace K) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hardyShiftMode b) (by
    rw [Submodule.eq_bot_iff]
    intro f hf
    apply Subtype.ext
    rw [Submodule.coe_zero]
    refine (bilateralShiftHilbertBasis b).repr.injective ?_
    rw [map_zero]
    apply lp.ext
    funext ⟨k, i⟩
    rw [HilbertBasis.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
    by_cases hk : 0 ≤ k
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [← coe_hardyShiftMode b j i]
      change ⟪hardyShiftMode b j i, f⟫_ℂ = 0
      exact (Submodule.mem_orthogonal _ _).mp hf (hardyShiftMode b j i)
        (Submodule.subset_span ⟨(j, i), rfl⟩)
    · have hinner : ⟪bilateralShiftHilbertBasis b (k, i), (f : Lp K 2 μT)⟫_ℂ =
          ⟪b i, AddCircle.fourierCoeff ((f : Lp K 2 μT) : UnitAddCircle → K) k⟫_ℂ := by
        rw [bilateralShiftHilbertBasis_apply]
        change ⟪circleLpMode b k i, (f : Lp K 2 μT)⟫_ℂ = _
        rw [← inner_fourierLp_comp_innerSL b k i (f : Lp K 2 μT),
          ← AddCircle.coe_fourierBasis, ← (AddCircle.fourierBasis (T := 1)).repr_apply_apply,
          AddCircle.fourierBasis_repr, fourierCoeff_comp_innerSL]
      rw [hinner, (mem_hardySubmodule_iff _).mp f.property k (by omega), inner_zero_right])

@[simp]
theorem hardyShiftHilbertBasis_apply {ι : Type*} (b : HilbertBasis ι ℂ K) (j : ℕ) (i : ι) :
    hardyShiftHilbertBasis b (j, i) = (hardyShift ^ j) (constHardyLp (b i)) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) (j, i)

end VectorHardyHilbert

/-! ### 3. The Pointwise Unilateral Shift `Ŝ` on `L²(𝕋, H²(𝕋, K))` -/

section PointwiseShift

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- The pointwise unilateral shift `(Ŝ f)(λ) = S(f(λ))` on `L²(𝕋, H²(𝕋, K))`. -/
def pointwiseShift :
    Lp (HardySpace K) 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
      Lp (HardySpace K) 2 (AddCircle.haarAddCircle (T := 1)) :=
  (hardyShift (E := K)).compLpL 2 (AddCircle.haarAddCircle (T := 1))

/-- Definitional unfolding of `VectorHardy.pointwiseShift`. -/
theorem pointwiseShift_def :
    (pointwiseShift (K := K)) =
      (hardyShift (E := K)).compLpL 2 (AddCircle.haarAddCircle (T := 1)) := by
  rfl

/-- Almost-everywhere evaluation of `pointwiseShift`. -/
theorem pointwiseShift_ae (f : Lp (HardySpace K) 2 (AddCircle.haarAddCircle (T := 1))) :
    (pointwiseShift f : UnitAddCircle → HardySpace K) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ hardyShift (f t) :=
  (hardyShift (E := K)).coeFn_compLpL f

@[simp]
theorem norm_pointwiseShift_apply
    (f : Lp (HardySpace K) 2 (AddCircle.haarAddCircle (T := 1))) :
    ‖pointwiseShift f‖ = ‖f‖ := by
  have hae : ∀ᵐ t ∂μT, ‖pointwiseShift f t‖ = ‖f t‖ := by
    filter_upwards [pointwiseShift_ae f] with t ht
    rw [ht, norm_hardyShift_apply]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.ge))

/-- `pointwiseShift` is a linear isometry on `L²(𝕋, H²(𝕋, K))`. -/
theorem isometry_pointwiseShift : Isometry (pointwiseShift (K := K)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_pointwiseShift_apply

/-- Powers of the bilateral shift `bilateralShiftPow k` commute with `pointwiseShift`. -/
theorem commute_bilateralShiftPow_pointwiseShift (k : ℤ) :
    Commute (bilateralShiftPow (K := HardySpace K) k) (pointwiseShift (K := K)) := by
  rw [Commute, SemiconjBy]
  apply ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  filter_upwards [bilateralShiftPow_ae k (pointwiseShift f), pointwiseShift_ae f,
    pointwiseShift_ae (bilateralShiftPow k f), bilateralShiftPow_ae k f] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- The bilateral shift commutes with the pointwise unilateral shift on `L²(𝕋, H²(𝕋, K))`. -/
theorem commute_bilateralShift_pointwiseShift :
    Commute (bilateralShift (K := HardySpace K)) (pointwiseShift (K := K)) :=
  commute_bilateralShiftPow_pointwiseShift 1

/-- Natural-number powers of `pointwiseShift` act pointwise via powers of `hardyShift`. -/
theorem pointwiseShift_pow (j : ℕ) :
    (pointwiseShift (K := K)) ^ j =
      ((hardyShift (E := K)) ^ j).compLpL 2 (AddCircle.haarAddCircle (T := 1)) := by
  induction j with
  | zero =>
      apply ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
      filter_upwards [((1 : HardySpace K →L[ℂ] HardySpace K)).coeFn_compLpL f]
        with t ht
      rw [pow_zero, one_apply_eq_self, pow_zero, ht, one_apply_eq_self]
  | succ j ih =>
      apply ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
      rw [pow_succ', mul_apply_eq_comp, ih]
      filter_upwards [pointwiseShift_ae (((hardyShift (E := K)) ^ j).compLpL 2 μT f),
        ((hardyShift (E := K)) ^ j).coeFn_compLpL f,
        ((hardyShift (E := K)) ^ (j + 1)).coeFn_compLpL f] with t h1 h2 h3
      rw [h1, h2, h3, pow_succ', mul_apply_eq_comp]

/-- Constant embedding `K → H²(𝕋, K) → L²(𝕋, H²(𝕋, K))`. -/
def constHardyCircleLp :
    K →L[ℂ] Lp (HardySpace K) 2 (AddCircle.haarAddCircle (T := 1)) :=
  constCircleLp.comp constHardyLp

/-- Definitional unfolding of `VectorHardy.constHardyCircleLp`. -/
theorem constHardyCircleLp_def :
    (constHardyCircleLp (K := K)) = constCircleLp.comp constHardyLp := by rfl

theorem constHardyCircleLp_apply (x : K) :
    constHardyCircleLp x = constCircleLp (constHardyLp x) := by rfl

@[simp]
theorem norm_constHardyCircleLp (x : K) : ‖constHardyCircleLp x‖ = ‖x‖ := by
  rw [constHardyCircleLp_apply, norm_constCircleLp, norm_constHardyLp]

/-- Commutation of `constCircleLp` with pointwise `L²` composition by a bounded operator. -/
theorem constCircleLp_compLpL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) (x : E) :
    L.compLpL 2 (AddCircle.haarAddCircle (T := 1)) (constCircleLp x) = constCircleLp (L x) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (constCircleLp x), coeFn_constCircleLp x,
    coeFn_constCircleLp (L x)] with t h1 h2 h3
  rw [h1, h2, h3]

end PointwiseShift

section PointwiseShiftHilbert

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The adjoint of `pointwiseShift` acts pointwise via `hardyShift.adjoint`. -/
theorem adjoint_pointwiseShift :
    ContinuousLinearMap.adjoint (pointwiseShift (K := K)) =
      (ContinuousLinearMap.adjoint (hardyShift (E := K))).compLpL 2
        (AddCircle.haarAddCircle (T := 1)) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.adjoint (hardyShift (E := K))).coeFn_compLpL f,
    pointwiseShift_ae g] with t hf hg
  rw [hf, hg, ContinuousLinearMap.adjoint_inner_left]

/-- **Double shift-orbit Hilbert basis of `L²(𝕋, H²(𝕋, K))`**: `{U^k Ŝ^j bᵢ}` (`k : ℤ`, `j : ℕ`,
`i : ι`) is a Hilbert basis of `L²(𝕋, H²(𝕋, K))`. -/
def pointwiseShiftHilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ K) :
    HilbertBasis (ℤ × ℕ × ι) ℂ (Lp (HardySpace K) 2 (AddCircle.haarAddCircle (T := 1))) :=
  bilateralShiftHilbertBasis (hardyShiftHilbertBasis b)

@[simp]
theorem pointwiseShiftHilbertBasis_apply {ι : Type*} (b : HilbertBasis ι ℂ K)
    (k : ℤ) (j : ℕ) (i : ι) :
    pointwiseShiftHilbertBasis b (k, j, i) =
      bilateralShiftPow k ((pointwiseShift ^ j) (constHardyCircleLp (b i))) := by
  rw [pointwiseShiftHilbertBasis, bilateralShiftHilbertBasis_apply,
    hardyShiftHilbertBasis_apply, pointwiseShift_pow, constHardyCircleLp_apply,
    constCircleLp_compLpL]

end PointwiseShiftHilbert

/-! ### 4. Multiplicity-One and `L²` Congruence Equivalences -/

section MultiplicityOne

/-- `hardySpaceComplexEquiv` intertwines `hardyShift` with the scalar Hardy Toeplitz shift
`toeplitz (fourierLp ⊤ 1)`. -/
theorem hardySpaceComplexEquiv_hardyShift (f : HardySpace ℂ) :
    hardySpaceComplexEquiv (hardyShift f) =
      toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) (hardySpaceComplexEquiv f) := by
  apply Subtype.ext
  rw [coe_hardySpaceComplexEquiv, coe_hardyShift_apply, coe_toeplitz_fourierLp_one_apply,
    Lp.multiplicationOperator_apply, coe_hardySpaceComplexEquiv]

/-- `hardySpaceComplexEquiv` sends constant `c` to `c • hardyBasis 0`. -/
theorem hardySpaceComplexEquiv_constHardyLp (c : ℂ) :
    hardySpaceComplexEquiv (constHardyLp c) = c • hardyBasis 0 := by
  apply Subtype.ext
  rw [coe_hardySpaceComplexEquiv, coe_constHardyLp_apply, SetLike.val_smul, coe_hardyBasis,
    Nat.cast_zero]
  apply Lp.ext
  filter_upwards [coeFn_constCircleLp c,
    Lp.coeFn_smul c (AddCircle.fourierBasis (T := 1) 0 : Lp ℂ 2 μT),
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, AddCircle.coe_fourierBasis, h3, AddCircle.fourier_zero,
    smul_eq_mul, mul_one]

/-- Lifting a linear isometric equivalence `e : E ≃ₗᵢ[ℂ] F` pointwise to
`L²(μ; E) ≃ₗᵢ[ℂ] L²(μ; F)`. -/
def compLpEquiv {α E F : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) : Lp E 2 μ ≃ₗᵢ[ℂ] Lp F 2 μ where
  toFun f := (e : E →L[ℂ] F).compLpL 2 μ f
  invFun f := (e.symm : F →L[ℂ] E).compLpL 2 μ f
  map_add' f g := ((e : E →L[ℂ] F).compLpL 2 μ).map_add f g
  map_smul' c f := ((e : E →L[ℂ] F).compLpL 2 μ).map_smul c f
  left_inv f := by
    apply Lp.ext
    filter_upwards [(e.symm : F →L[ℂ] E).coeFn_compLpL ((e : E →L[ℂ] F).compLpL 2 μ f),
      (e : E →L[ℂ] F).coeFn_compLpL f] with t h1 h2
    rw [h1, h2]
    exact e.symm_apply_apply (f t)
  right_inv f := by
    apply Lp.ext
    filter_upwards [(e : E →L[ℂ] F).coeFn_compLpL ((e.symm : F →L[ℂ] E).compLpL 2 μ f),
      (e.symm : F →L[ℂ] E).coeFn_compLpL f] with t h1 h2
    rw [h1, h2]
    exact e.apply_symm_apply (f t)
  norm_map' f := by
    change ‖((e : E →L[ℂ] F).compLpL 2 μ f)‖ = ‖f‖
    have hae : ∀ᵐ t ∂μ, ‖((e : E →L[ℂ] F).compLpL 2 μ f) t‖ = ‖f t‖ := by
      filter_upwards [(e : E →L[ℂ] F).coeFn_compLpL f] with t ht
      rw [ht]
      exact e.norm_map (f t)
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.le))
      (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.ge))

@[simp]
theorem compLpEquiv_apply {α E F : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (f : Lp E 2 μ) :
    compLpEquiv μ e f = (e : E →L[ℂ] F).compLpL 2 μ f := by
  rfl

@[simp]
theorem compLpEquiv_symm {α E F : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) :
    (compLpEquiv μ e).symm = compLpEquiv μ e.symm := by
  ext f
  rfl

/-- `compLpEquiv` intertwines `bilateralShiftPow k`. -/
theorem compLpEquiv_bilateralShiftPow {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (k : ℤ)
    (f : Lp E 2 (AddCircle.haarAddCircle (T := 1))) :
    compLpEquiv (AddCircle.haarAddCircle (T := 1)) e (bilateralShiftPow k f) =
      bilateralShiftPow k (compLpEquiv (AddCircle.haarAddCircle (T := 1)) e f) := by
  rw [compLpEquiv_apply, compLpEquiv_apply]
  apply Lp.ext
  filter_upwards [(e : E →L[ℂ] F).coeFn_compLpL (bilateralShiftPow k f),
    bilateralShiftPow_ae k f,
    bilateralShiftPow_ae k ((e : E →L[ℂ] F).compLpL 2 μT f),
    (e : E →L[ℂ] F).coeFn_compLpL f] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- `compLpEquiv` sends constant `constCircleLp x` to `constCircleLp (e x)`. -/
theorem compLpEquiv_constCircleLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (x : E) :
    compLpEquiv (AddCircle.haarAddCircle (T := 1)) e (constCircleLp x) = constCircleLp (e x) := by
  rw [compLpEquiv_apply]
  exact constCircleLp_compLpL (e : E →L[ℂ] F) x

/-- Canonical linear isometric equivalence between `L²(𝕋, VectorHardy.HardySpace ℂ)` and
`L²(𝕋, TauCeti.HardySpace)`. -/
def lpHardySpaceComplexEquiv :
    Lp (HardySpace ℂ) 2 (AddCircle.haarAddCircle (T := 1)) ≃ₗᵢ[ℂ]
      Lp TauCeti.HardySpace 2 (AddCircle.haarAddCircle (T := 1)) :=
  compLpEquiv (AddCircle.haarAddCircle (T := 1)) hardySpaceComplexEquiv

/-- Definitional unfolding of `VectorHardy.lpHardySpaceComplexEquiv`. -/
theorem lpHardySpaceComplexEquiv_def :
    lpHardySpaceComplexEquiv =
      compLpEquiv (AddCircle.haarAddCircle (T := 1)) hardySpaceComplexEquiv := by
  rfl

/-- Canonical linear isometric equivalence between `ℓ²(ι)` (`[Unique ι]`) and `ℂ`. -/
def lpUniqueEquiv (ι : Type*) [Unique ι] : lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] ℂ :=
  LinearIsometryEquiv.symm
    { toFun := fun c ↦ lp.single 2 (default : ι) c
      invFun := fun f ↦ f default
      left_inv := fun c ↦ by simp
      right_inv := fun f ↦ by
        ext i
        rw [Unique.eq_default i, lp.single_apply_self]
      map_add' := fun a b ↦ by
        ext i
        by_cases hi : i = default <;> simp [lp.single_apply, hi]
      map_smul' := fun c a ↦ by
        ext i
        by_cases hi : i = default <;> simp [lp.single_apply, hi]
      norm_map' := fun c ↦ by simp [lp.norm_single] }

@[simp]
theorem lpUniqueEquiv_apply (ι : Type*) [Unique ι] (f : lp (fun _ : ι ↦ ℂ) 2) :
    lpUniqueEquiv ι f = f default := by
  rfl

@[simp]
theorem lpUniqueEquiv_symm_apply (ι : Type*) [Unique ι] (c : ℂ) :
    (lpUniqueEquiv ι).symm c = lp.single 2 (default : ι) c := by
  rfl

end MultiplicityOne

/-! ### 5. Separability of Hilbert Spaces with Countable Bases -/

section Separability

private def qratC (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

private lemma denseRange_qratC : DenseRange qratC := by
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_forall fun z ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨_, ⟨a, rfl⟩, hqa⟩ := Metric.mem_closure_iff.mp
    ((Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ Set.mem_univ z.re) (ε / 2) (half_pos hε)
  obtain ⟨_, ⟨b, rfl⟩, hqb⟩ := Metric.mem_closure_iff.mp
    ((Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ Set.mem_univ z.im) (ε / 2) (half_pos hε)
  refine ⟨qratC (a, b), ⟨(a, b), rfl⟩, ?_⟩
  have hsub : z - qratC (a, b) =
      ((z.re - (a : ℝ) : ℝ) : ℂ) + ((z.im - (b : ℝ) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [qratC]
  rw [dist_eq_norm, hsub]
  calc ‖((z.re - (a : ℝ) : ℝ) : ℂ) + ((z.im - (b : ℝ) : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((z.re - (a : ℝ) : ℝ) : ℂ)‖ + ‖((z.im - (b : ℝ) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = dist z.re (a : ℝ) + dist z.im (b : ℝ) := by
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.dist_eq]
    _ < ε / 2 + ε / 2 := add_lt_add hqa hqb
    _ = ε := add_halves ε

private def qratBasisSum {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (xs : List (ι × (ℚ × ℚ))) : H :=
  (xs.map fun p ↦ qratC p.2 • b p.1).sum

/-- Every complex inner product space admitting a countable Hilbert basis is separable. -/
theorem separableSpace_of_hilbertBasis {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) : TopologicalSpace.SeparableSpace H := by
  classical
  refine ⟨⟨Set.range (qratBasisSum b), Set.countable_range _, ?_⟩⟩
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hdense_span : Dense (Submodule.span ℂ (Set.range b) : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hy_span, hxy⟩ := Metric.mem_closure_iff.mp
    (hdense_span.closure_eq ▸ Set.mem_univ x) (ε / 2) (half_pos hε)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_span
  let s : Finset ι := c.support
  let r : ℝ := (ε / 2) / ((s.card : ℝ) + 1)
  have hr : 0 < r := by positivity
  have hq : ∀ i : ι, ∃ q : ℚ × ℚ, ‖c i - qratC q‖ < r := fun i ↦ by
    obtain ⟨_, ⟨q, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp
      (denseRange_qratC.closure_eq ▸ Set.mem_univ (c i)) r hr
    exact ⟨q, by simpa only [dist_eq_norm] using hdist⟩
  choose q hq_lt using hq
  let xs : List (ι × (ℚ × ℚ)) := s.toList.map fun i ↦ (i, q i)
  have hxs_sum : qratBasisSum b xs = ∑ i ∈ s, qratC (q i) • b i := by
    simp [qratBasisSum, xs, Function.comp_def, ← Finset.sum_map_toList]
  refine ⟨qratBasisSum b xs, ⟨xs, rfl⟩, ?_⟩
  have hy_sub : dist (c.sum fun i a ↦ a • b i) (qratBasisSum b xs) < ε / 2 := by
    change dist (∑ i ∈ s, c i • b i) (qratBasisSum b xs) < ε / 2
    rw [hxs_sum, dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ i ∈ s, (c i • b i - qratC (q i) • b i)‖
        ≤ ∑ i ∈ s, ‖c i • b i - qratC (q i) • b i‖ := norm_sum_le s _
      _ = ∑ i ∈ s, ‖c i - qratC (q i)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← sub_smul, norm_smul, b.orthonormal.1 i, mul_one]
      _ ≤ ∑ _i ∈ s, r := Finset.sum_le_sum fun i _ ↦ (hq_lt i).le
      _ = (s.card : ℝ) * r := by simp
      _ < ((s.card : ℝ) + 1) * r := by gcongr; linarith
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
  exact (dist_triangle x _ _).trans_lt ((add_lt_add hxy hy_sub).trans_eq (add_halves ε))

/-- `TauCeti.HardySpace` is separable. -/
theorem separableSpace_scalarHardySpace :
    TopologicalSpace.SeparableSpace TauCeti.HardySpace :=
  separableSpace_of_hilbertBasis hardyBasis

/-- `VectorHardy.HardySpace K` is separable whenever `K` is a separable Hilbert space. -/
theorem separableSpace_vectorHardySpace (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K] :
    TopologicalSpace.SeparableSpace (HardySpace K) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ K
  have hdisj : Pairwise (Function.onFun Disjoint fun i : w ↦ Metric.ball (b i) (1 / 2)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hdist : dist (b i) (b j) = √2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := ℂ),
        b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij, map_zero]
      norm_num
    have hgt : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hw : Countable w := hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  exact separableSpace_of_hilbertBasis (hardyShiftHilbertBasis b)

/-- `L²(𝕋, K)` is separable whenever `K` is a separable Hilbert space. -/
theorem separableSpace_lp_circle (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K] :
    TopologicalSpace.SeparableSpace (Lp K 2 (AddCircle.haarAddCircle (T := 1))) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ K
  have hdisj : Pairwise (Function.onFun Disjoint fun i : w ↦ Metric.ball (b i) (1 / 2)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hdist : dist (b i) (b j) = √2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := ℂ),
        b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij, map_zero]
      norm_num
    have hgt : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hw : Countable w := hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  exact separableSpace_of_hilbertBasis (bilateralShiftHilbertBasis b)

/-- `ℓ²(ι, ℂ)` is separable whenever `ι` is countable. -/
theorem separableSpace_lp_two (ι : Type*) [Countable ι] :
    TopologicalSpace.SeparableSpace (lp (fun _ : ι ↦ ℂ) 2) :=
  separableSpace_of_hilbertBasis (default : HilbertBasis ι ℂ (lp (fun _ : ι ↦ ℂ) 2))

end Separability

end VectorHardy
