module

public import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Basic

import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate.Basic
import PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.PDE.Parabolic.Holder.HeatEquation

/-!
# Global Forward Parabolic Cauchy Isomorphism and Inverse Stability

Building on `PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Basic`,
`PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate`,
`PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift`, `TauCeti.heatInitialDataCLE`, and
`ContinuousLinearMap.surjective_iff_of_forall_norm_le_lineMap`, this module establishes global
well-posedness, Banach space isomorphisms, quantitative inverse stability, and active evaluation
witnesses for second-order variable-coefficient forward parabolic Cauchy problems on closed slabs
`ℝⁿ × [t₀, t₁]`:

1. **Global forward Cauchy Banach space isomorphism**: for `0 < α < 1`, `t₀ < t₁`, and uniformly
   elliptic `aⁱʲ`, conjugating `TauCeti.heatInitialDataCLE` by `timeShiftLIE t₀` proves
   surjectivity at `(I, 0, 0)`, and convex homotopy via the method of continuity yields
   `euclideanCauchyDataCLE` and unique Cauchy solvability.
2. **Uniform inverse bounds and coefficient stability**: uniform inverse bounds
   (`≤ C_par (‖f‖ + ‖g‖)` and operator norm `≤ 2 C_par`), explicit `4 C_par²` Lipschitz dependence
   on `(a, b, c)`, openness of the uniformly elliptic Hölder coefficient domain, and operator-norm
   continuity of the inverse across the coefficient domain and along continuous parameter families.
3. **Active linear-in-time witness and concrete evaluation**: `linearTime` (`(x, t) ↦ t - t₀`)
   verifies `(∂ₜ - Δ)⁻¹(1, 0)(x, t) = t` on `ℝ¹ × [0, 1]`.

## Main declarations

* `TauCeti.ParabolicC2HolderSpace.surjective_euclideanCauchyDataL_one`,
  `TauCeti.ParabolicC2HolderSpace.lineMap_euclideanCauchyDataL`,
  `TauCeti.ParabolicC2HolderSpace.surjective_euclideanCauchyDataL`,
  `TauCeti.ParabolicC2HolderSpace.bijective_euclideanCauchyDataL`,
  `TauCeti.ParabolicC2HolderSpace.isInvertible_euclideanCauchyDataL`,
  `TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataCLE`,
  `TauCeti.ParabolicC2HolderSpace.existsUnique_euclideanParabolicOperatorL_and_spatialTrace`.
* `TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanCauchyDataCLE_symm_le`,
  `TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanCauchyDataCLE_symm_le_of_norm_le`,
  `TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanCauchyDataCLE_symm_le_single`,
  `TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanCauchyDataCLE_symm_sub_le`,
  `TauCeti.ParabolicC2HolderSpace.isOpen_setOf_uniformlyElliptic_coeff`,
  `TauCeti.ParabolicC2HolderSpace.continuousOn_inverse_euclideanCauchyDataL`,
  `TauCeti.ParabolicC2HolderSpace.continuousOn_inverse_euclideanCauchyDataL_coeff`.
* `TauCeti.ParabolicC2HolderSpace.linearTime`,
  `TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataCLE_symm_const_one_zero`,
  `TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataCLE_symm_fin_one_unit_slab`.
-/

public section

noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Set ParabolicSpaceTime
open scoped NNReal BoundedContinuousFunction Topology

/-! ### Forward Variable-Coefficient Cauchy Isomorphism and Inverse Stability -/

section ForwardCauchyIsomorphism

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

private local instance : NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private local instance : NormedAddCommGroup
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

/-- **Time-shifted heat Cauchy surjectivity** on `ℝⁿ × [t₀, t₁]` via `heatInitialDataCLE` and
`timeShiftLIE t₀`. -/
theorem surjective_euclideanCauchyDataL_one {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : 0 < α) (hα1 : α < 1) :
    Function.Surjective (euclideanCauchyDataL (ht := ht) hα1.le
      (fun i j : ι ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0) := by
  rintro ⟨f, g⟩
  let T : ℝ≥0 := ⟨t₁ - t₀, sub_nonneg.2 ht.le⟩
  have hT : (0 : ℝ) < T := sub_pos.2 ht
  have ha : (0 : ℝ) = t₀ - t₀ := (sub_self t₀).symm
  have hb : (T : ℝ) = t₁ - t₀ := rfl
  let S₂ := timeShiftLIE (α := α) (E := EuclideanSpace ℝ ι) (F := ℝ) (hab := ht) t₀ ha hb hT
  let S₀ := HolderSpace.slabTimeShiftLIE (α := α) (E := EuclideanSpace ℝ ι) (F := ℝ) t₀ ha hb
  let v := (TauCeti.heatInitialDataCLE (ι := ι) hα hα1 hT).symm (S₀ f, g)
  refine ⟨S₂.symm v, ?_⟩
  have hv : TauCeti.heatInitialDataL hα1.le hT v = (S₀ f, g) := by
    rw [← TauCeti.heatInitialDataCLE_apply hα hα1, ContinuousLinearEquiv.apply_symm_apply]
  have hS₂ : S₂ (S₂.symm v) = v := S₂.apply_symm_apply v
  rw [euclideanCauchyDataL_apply]
  apply Prod.ext
  · apply S₀.injective
    have hint := euclideanParabolicOperatorL_timeShiftLIE hα1.le t₀ ha hb hT
      (fun i j : ι ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0 (S₂.symm v)
    dsimp only [S₀, S₂] at hS₂ ⊢
    rw [← hint, hS₂]
    have ha_eq : (fun i j : ι ↦ HolderSpace.slabTimeShiftLIE
        (α := α) (E := EuclideanSpace ℝ ι) (F := ℝ) t₀ ha hb
        (HolderSpace.const (α := α) ((1 : Matrix ι ι ℝ) i j))) =
        fun i j ↦ HolderSpace.const (α := α) ((1 : Matrix ι ι ℝ) i j) := by ext i j p; simp
    have hb_eq : (fun i : ι ↦ HolderSpace.slabTimeShiftLIE
        (α := α) (E := EuclideanSpace ℝ ι) (F := ℝ) t₀ ha hb
        ((0 : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) i)) = 0 := by
      ext i p; simp
    have hc_eq : HolderSpace.slabTimeShiftLIE
        (α := α) (E := EuclideanSpace ℝ ι) (F := ℝ) t₀ ha hb
        (0 : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) = 0 := map_zero _
    rw [ha_eq, hb_eq, hc_eq,
      ← TauCeti.heatInitialDataL_fst_eq_euclideanParabolicOperatorL hα1.le v, hv]
  · dsimp only
    rw [← spatialTraceL_timeShiftLIE_left t₀ ha hb hT (S₂.symm v), hS₂,
      ← TauCeti.heatInitialDataL_snd hα1.le v, hv]

/-- Affine-combination identity for `euclideanCauchyDataL`: for every `s ∈ ℝ`, `AffineMap.lineMap`
between two Cauchy operators equals `euclideanCauchyDataL` at the affine-interpolated coefficients
`(1 - s) • a₀ + s • a`, `(1 - s) • b₀ + s • b`, `(1 - s) • c₀ + s • c`. -/
theorem lineMap_euclideanCauchyDataL {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hα : α ≤ 1)
    (a₀ a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b₀ b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c₀ c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) (s : ℝ) :
    AffineMap.lineMap (euclideanCauchyDataL (ht := ht) hα a₀ b₀ c₀)
        (euclideanCauchyDataL hα a b c) s =
      euclideanCauchyDataL hα ((1 - s) • a₀ + s • a) ((1 - s) • b₀ + s • b)
        ((1 - s) • c₀ + s • c) := by
  ext u : 1
  rw [AffineMap.lineMap_apply_module, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    euclideanCauchyDataL_apply, euclideanCauchyDataL_apply, euclideanCauchyDataL_apply]
  apply Prod.ext
  · ext p
    simp only [Prod.smul_mk, Prod.mk_add_mk, HolderSpace.add_apply, HolderSpace.smul_apply,
      smul_eq_mul, euclideanParabolicOperatorL_apply, Pi.add_apply, Pi.smul_apply]
    have hA : ∑ i, ∑ j, ((1 - s) * a₀ i j p + s * a i j p) *
          spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (1 - s) * ∑ i, ∑ j, a₀ i j p *
          spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        s * ∑ i, ∑ j, a i j p *
          spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hB : ∑ i, ((1 - s) * b₀ i p + s * b i p) * spatialFDerivL u p (EuclideanSpace.single i 1) =
        (1 - s) * ∑ i, b₀ i p * spatialFDerivL u p (EuclideanSpace.single i 1) +
        s * ∑ i, b i p * spatialFDerivL u p (EuclideanSpace.single i 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hA, hB]; ring
  · ext x
    simp only [Prod.smul_mk, Prod.mk_add_mk, CkHolderSpace.coe_add, CkHolderSpace.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Surjectivity of the variable-coefficient forward Cauchy operator** via convex homotopy
from `(I, 0, 0)` and `ContinuousLinearMap.surjective_iff_of_forall_norm_le_lineMap`. -/
theorem surjective_euclideanCauchyDataL {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : 0 < α) (hα1 : α < 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    Function.Surjective (euclideanCauchyDataL (ht := ht) hα1.le a b c) := by
  let a₀ : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
    fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)
  obtain ⟨M_coeff, Lam, hM1, hLam1, ha_high, ha_norm, hb_norm, hc_norm⟩ :=
    coeff_bounds_of_tuple a b c
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate (ι := ι) hα hα1
      (lt_min zero_lt_one hlam) Lam (zero_le_one.trans hM1) (sub_nonneg.2 ht.le)
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
      ‖u‖ ≤ (2 * C₀) * ‖AffineMap.lineMap
        (euclideanCauchyDataL (ht := ht) hα1.le a₀ 0 0)
        (euclideanCauchyDataL (ht := ht) hα1.le a b c) s u‖ := fun s hs u ↦ by
    have hs0 : 0 ≤ s := hs.1
    have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    rw [lineMap_euclideanCauchyDataL, smul_zero, zero_add, smul_zero, zero_add]
    let a_s := (1 - s) • a₀ + s • a
    have hmat_s : ∀ p, (Matrix.of fun i j ↦ a_s i j p) =
        (1 - s) • (1 : Matrix ι ι ℝ) + s • Matrix.of fun i j ↦ a i j p := fun p ↦ by
      ext i j; simp [a_s, a₀]
    have ha_s_low : ∀ p (ξ : EuclideanSpace ℝ ι),
        min 1 lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a_s i j p).toQuadraticForm' ξ := fun p ξ ↦ by
      rw [hmat_s p, Matrix.toQuadraticForm'_add, Matrix.toQuadraticForm'_smul,
        Matrix.toQuadraticForm'_smul, _root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, PDE.toQuadraticForm'_one, smul_eq_mul, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 lam) (sq_nonneg ‖ξ‖),
        (mul_le_mul_of_nonneg_right (min_le_right 1 lam) (sq_nonneg ‖ξ‖)).trans (ha_low p ξ)]
    have ha_s_high : ∀ p (ξ : EuclideanSpace ℝ ι),
        (Matrix.of fun i j ↦ a_s i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := fun p ξ ↦ by
      rw [hmat_s p, Matrix.toQuadraticForm'_add, Matrix.toQuadraticForm'_smul,
        Matrix.toQuadraticForm'_smul, _root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, PDE.toQuadraticForm'_one, smul_eq_mul, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hLam1 (sq_nonneg ‖ξ‖), ha_high p ξ]
    have ha_s_norm : ∀ i j, ‖a_s i j‖ ≤ M_coeff := fun i j ↦ by
      change ‖(1 - s) • a₀ i j + s • a i j‖ ≤ M_coeff
      have h0_le : ‖a₀ i j‖ ≤ M_coeff := ((HolderSpace.norm_const_le _).trans
        (by by_cases hij : i = j <;> simp [Matrix.one_apply, hij])).trans hM1
      calc ‖(1 - s) • a₀ i j + s • a i j‖ ≤ ‖(1 - s) • a₀ i j‖ + ‖s • a i j‖ := norm_add_le _ _
        _ = (1 - s) * ‖a₀ i j‖ + s * ‖a i j‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs1, Real.norm_of_nonneg hs0]
        _ ≤ (1 - s) * M_coeff + s * M_coeff :=
            add_le_add (mul_le_mul_of_nonneg_left h0_le hs1)
              (mul_le_mul_of_nonneg_left (ha_norm i j) hs0)
        _ = M_coeff := by ring
    have hb_s_norm : ∀ i, ‖(s • b) i‖ ≤ M_coeff := fun i ↦ by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hb_norm i)
    have hc_s_norm : ‖s • c‖ ≤ M_coeff := by
      rw [norm_smul, Real.norm_of_nonneg hs0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hc_norm
    have hest := hC₀ ht le_rfl a_s (s • b) (s • c)
      ha_s_low ha_s_high ha_s_norm hb_s_norm hc_s_norm u
    rw [euclideanCauchyDataL_apply, Prod.norm_def]
    set m := max ‖euclideanParabolicOperatorL hα1.le a_s (s • b) (s • c) u‖
      ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖
    have hsum : ‖euclideanParabolicOperatorL hα1.le a_s (s • b) (s • c) u‖ +
        ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖ ≤ 2 * m := by
      linarith [le_max_left ‖euclideanParabolicOperatorL hα1.le a_s (s • b) (s • c) u‖
          ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖,
        le_max_right ‖euclideanParabolicOperatorL hα1.le a_s (s • b) (s • c) u‖
          ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖]
    exact hest.trans ((mul_le_mul_of_nonneg_left hsum hC₀_pos.le).trans_eq (by ring))
  exact (ContinuousLinearMap.surjective_iff_of_forall_norm_le_lineMap hline).mp
    (surjective_euclideanCauchyDataL_one ht hα hα1)

section FixedSlabForward

variable {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : 0 < α) (hα1 : α < 1)
  (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
  (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
  (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
  {lam : ℝ} (hlam : 0 < lam)
  (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
    lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
include hα hlam ha_low

/-- **Bijectivity of the variable-coefficient forward Cauchy operator.** -/
theorem bijective_euclideanCauchyDataL :
    Function.Bijective (euclideanCauchyDataL (ht := ht) hα1.le a b c) :=
  ⟨injective_euclideanCauchyDataL hα1.le fun p ξ ↦
      (mul_nonneg hlam.le (sq_nonneg ‖ξ‖)).trans (ha_low p ξ),
    surjective_euclideanCauchyDataL ht hα hα1 a b c hlam ha_low⟩

/-- **Invertibility of the variable-coefficient forward Cauchy operator** as a continuous linear
map between Banach spaces (`ContinuousLinearMap.IsInvertible`). -/
theorem isInvertible_euclideanCauchyDataL :
    (euclideanCauchyDataL (ht := ht) hα1.le a b c).IsInvertible := by
  obtain ⟨C_par, hC_pos, hC⟩ :=
    exists_norm_le_of_euclideanParabolicOperatorL ht hα hα1 hlam ha_low
  refine ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le
    (surjective_euclideanCauchyDataL ht hα hα1 a b c hlam ha_low) (C := 2 * C_par) fun u ↦ ?_
  rw [euclideanCauchyDataL_apply, Prod.norm_def]
  set m := max ‖euclideanParabolicOperatorL hα1.le a b c u‖
    ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖
  have hsum : ‖euclideanParabolicOperatorL hα1.le a b c u‖ +
      ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖ ≤ 2 * m := by
    linarith [le_max_left ‖euclideanParabolicOperatorL hα1.le a b c u‖
        ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖,
      le_max_right ‖euclideanParabolicOperatorL hα1.le a b c u‖
        ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖]
  exact (hC u).trans ((mul_le_mul_of_nonneg_left hsum hC_pos.le).trans_eq (by ring))

/-- **Global Banach space isomorphism for the variable-coefficient forward Cauchy problem.** -/
def euclideanCauchyDataCLE :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht ≃L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ ×
        CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ :=
  let hinv := isInvertible_euclideanCauchyDataL ht hα hα1 a b c hlam ha_low
  ContinuousLinearEquiv.ofContinuousLinearMap (euclideanCauchyDataL hα1.le a b c)
    (euclideanCauchyDataL hα1.le a b c).inverse hinv.self_comp_inverse hinv.inverse_comp_self

/-- The underlying continuous linear map of `euclideanCauchyDataCLE` is `euclideanCauchyDataL`. -/
theorem euclideanCauchyDataCLE_def :
    (euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).toContinuousLinearMap =
      euclideanCauchyDataL hα1.le a b c := by
  rw [euclideanCauchyDataCLE, ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap]

/-- Applying `euclideanCauchyDataCLE` evaluates `euclideanCauchyDataL`. -/
@[simp, grind =] theorem euclideanCauchyDataCLE_apply
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) :
    euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low u =
      euclideanCauchyDataL hα1.le a b c u :=
  DFunLike.congr_fun (euclideanCauchyDataCLE_def ht hα hα1 a b c hlam ha_low) u

/-- The underlying continuous linear map of `(euclideanCauchyDataCLE ...).symm` is
`(euclideanCauchyDataL ...).inverse`. -/
theorem euclideanCauchyDataCLE_symm_toContinuousLinearMap :
    (euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).symm.toContinuousLinearMap =
      (euclideanCauchyDataL hα1.le a b c).inverse := by
  rw [← ContinuousLinearMap.inverse_equiv, euclideanCauchyDataCLE_def]

/-- Applying `(euclideanCauchyDataCLE ...).symm` evaluates `(euclideanCauchyDataL ...).inverse`. -/
@[simp, grind =] theorem euclideanCauchyDataCLE_symm_apply
    (d : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ ×
      CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    (euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).symm d =
      (euclideanCauchyDataL hα1.le a b c).inverse d :=
  DFunLike.congr_fun
    (euclideanCauchyDataCLE_symm_toContinuousLinearMap ht hα hα1 a b c hlam ha_low) d

/-- Characterization of the inverse Cauchy solution operator: `(euclideanCauchyDataCLE ...).symm
(f, g) = u` if and only if `u` solves `euclideanParabolicOperatorL hα1.le a b c u = f` with initial
spatial trace `spatialTraceL t₀ u = g`. -/
theorem euclideanCauchyDataCLE_symm_eq_iff
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) :
    (euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).symm (f, g) = u ↔
      euclideanParabolicOperatorL hα1.le a b c u = f ∧
        spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u = g := by
  rw [(euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).symm_apply_eq, eq_comm,
    euclideanCauchyDataCLE_apply, euclideanCauchyDataL_apply, Prod.mk.injEq]

/-- **Unique global solvability of the variable-coefficient parabolic Cauchy problem.** -/
theorem existsUnique_euclideanParabolicOperatorL_and_spatialTrace
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    ∃! u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
      euclideanParabolicOperatorL hα1.le a b c u = f ∧
        spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u = g :=
  ⟨(euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).symm (f, g),
    (euclideanCauchyDataCLE_symm_eq_iff ht hα hα1 a b c hlam ha_low f g _).mp rfl,
    fun _ hu ↦ ((euclideanCauchyDataCLE_symm_eq_iff ht hα hα1 a b c hlam ha_low f g _).mpr
      hu).symm⟩

end FixedSlabForward

/-- **Uniform inverse norm bound for the variable-coefficient Cauchy problem.** Across the
`(lam, Lam, M_coeff, T_max)` class, `‖Φ⁻¹(f, g)‖ ≤ C_par * (‖f‖ + ‖g‖)` and `‖Φ⁻¹‖ ≤ 2 * C_par`. -/
theorem exists_norm_euclideanCauchyDataCLE_symm_le (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C_par > 0, ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) → (∀ i, ‖b i‖ ≤ M_coeff) → ‖c‖ ≤ M_coeff →
        (∀ f g, ‖(euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).symm (f, g)‖ ≤
          C_par * (‖f‖ + ‖g‖)) ∧
        ‖(euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).symm.toContinuousLinearMap‖ ≤
          2 * C_par := by
  obtain ⟨C_par, hC_pos, hC⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate (ι := ι) hα hα1 hlam Lam hM hT_max
  refine ⟨C_par, hC_pos, fun {t₀ t₁} ht hT a b c ha_low ha_high ha_n hb_n hc_n ↦
    symm_bounds_of_parabolic_le _ hC_pos.le fun u ↦ ?_⟩
  rw [euclideanCauchyDataCLE_apply, euclideanCauchyDataL_apply]
  exact hC ht hT a b c ha_low ha_high ha_n hb_n hc_n u

/-- Convenience form of `exists_norm_euclideanCauchyDataCLE_symm_le` deriving `Lam`. -/
theorem exists_norm_euclideanCauchyDataCLE_symm_le_of_norm_le (hα : 0 < α) (hα1 : α < 1)
    {lam : ℝ} (hlam : 0 < lam) {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C_par > 0, ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ),
        (∀ i j, ‖a i j‖ ≤ M_coeff) → (∀ i, ‖b i‖ ≤ M_coeff) → ‖c‖ ≤ M_coeff →
        (∀ f g, ‖(euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).symm (f, g)‖ ≤
          C_par * (‖f‖ + ‖g‖)) ∧
        ‖(euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).symm.toContinuousLinearMap‖ ≤
          2 * C_par := by
  obtain ⟨C_par, hC_pos, hC⟩ := exists_norm_euclideanCauchyDataCLE_symm_le (ι := ι) hα hα1 hlam
    ((Fintype.card ι : ℝ) ^ 2 * M_coeff) hM hT_max
  exact ⟨C_par, hC_pos, fun {t₀ t₁} ht hT a b c ha_low ha_n hb_n hc_n ↦
    hC ht hT a b c ha_low (quadraticForm'_le_card_sq_mul ha_n) ha_n hb_n hc_n⟩

/-- Single-operator inverse norm bound for `euclideanCauchyDataCLE` requiring only `0 < lam` and
`ha_low` (computing `Lam = max 1 (∑ i, ∑ j, ‖a i j‖)` and `M_coeff` automatically). -/
theorem exists_norm_euclideanCauchyDataCLE_symm_le_single {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hα : 0 < α) (hα1 : α < 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    ∃ C_par > 0,
      (∀ f g, ‖(euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).symm (f, g)‖ ≤
        C_par * (‖f‖ + ‖g‖)) ∧
      ‖(euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).symm.toContinuousLinearMap‖ ≤
        2 * C_par := by
  obtain ⟨M_coeff, Lam, hM1, -, ha_up, ha_n, hb_n, hc_n⟩ := coeff_bounds_of_tuple a b c
  obtain ⟨C_par, hC_pos, hC⟩ := exists_norm_euclideanCauchyDataCLE_symm_le (ι := ι) hα hα1 hlam Lam
    (zero_le_one.trans hM1) (sub_nonneg.2 ht.le)
  exact ⟨C_par, hC_pos, hC ht le_rfl a b c ha_low ha_up ha_n hb_n hc_n⟩

/-- **Lipschitz dependence of the forward Cauchy inverse on Hölder coefficients.** -/
theorem exists_norm_euclideanCauchyDataCLE_symm_sub_le (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C_par > 0, ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
        (ha'_low : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) → (∀ i, ‖b i‖ ≤ M_coeff) → ‖c‖ ≤ M_coeff →
        (∀ i j, ‖a' i j‖ ≤ M_coeff) → (∀ i, ‖b' i‖ ≤ M_coeff) → ‖c'‖ ≤ M_coeff →
        ‖(euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).symm.toContinuousLinearMap -
          (euclideanCauchyDataCLE ht hα hα1 a' b' c' hlam ha'_low).symm.toContinuousLinearMap‖ ≤
          4 * C_par ^ 2 *
            (∑ i, ∑ j, ‖a i j - a' i j‖ + 24 * ∑ i, ‖b i - b' i‖ + 24 * ‖c - c'‖) := by
  obtain ⟨C_par, hC_pos, hC⟩ :=
    exists_norm_euclideanCauchyDataCLE_symm_le (ι := ι) hα hα1 hlam Lam hM hT_max
  refine ⟨C_par, hC_pos, fun {t₀ t₁} ht hT a a' b b' c c' ha_low ha'_low ha_up ha'_up
      ha_n hb_n hc_n ha'_n hb'_n hc'_n ↦
    symm_sub_le_of_parabolic_opNorm _ _ hC_pos.le
      (hC ht hT a b c ha_low ha_up ha_n hb_n hc_n).2
      (hC ht hT a' b' c' ha'_low ha'_up ha'_n hb'_n hc'_n).2 ?_⟩
  rw [euclideanCauchyDataCLE_def, euclideanCauchyDataCLE_def]
  exact norm_euclideanCauchyDataL_sub_le hα1.le

/-- The domain of uniformly elliptic Hölder coefficient tuples `(a, b, c)` (those admitting
`lam > 0` with `lam * ‖ξ‖ ^ 2 ≤ (a p).toQuadraticForm' ξ` for all `p, ξ`) is open in the product
norm topology on `(ι → ι → C_b^{α,α/2}) × (ι → C_b^{α,α/2}) × C_b^{α,α/2}`. -/
theorem isOpen_setOf_uniformlyElliptic_coeff {t₀ t₁ : ℝ} :
    IsOpen {abc :
        (ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) ×
          (ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) ×
            HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ |
      ∃ lam > 0, ∀ p (ξ : EuclideanSpace ℝ ι),
        lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ abc.1 i j p).toQuadraticForm' ξ} := by
  rw [Metric.isOpen_iff]
  rintro abc ⟨lam, hlam, ha_low⟩
  let r : ℝ := (lam / 2) / ((Fintype.card ι : ℝ) ^ 2 + 1)
  have hden : 0 < (Fintype.card ι : ℝ) ^ 2 + 1 := by positivity
  have hr : 0 < r := div_pos (half_pos hlam) hden
  refine ⟨r, hr, fun abc' habc' ↦ ⟨lam / 2, half_pos hlam, fun p ξ ↦ ?_⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at habc'
  have hpt : ∀ i j, |abc.1 i j p - abc'.1 i j p| ≤ r := fun i j ↦ by
    have h1 : ‖abc.1 i j - abc'.1 i j‖ ≤ ‖abc.1 - abc'.1‖ :=
      (norm_le_pi_norm (abc.1 i - abc'.1 i) j).trans (norm_le_pi_norm (abc.1 - abc'.1) i)
    have h2 : ‖abc.1 - abc'.1‖ ≤ ‖abc - abc'‖ := le_max_left _ _
    have h3 : |abc.1 i j p - abc'.1 i j p| ≤ ‖abc.1 i j - abc'.1 i j‖ := by
      simpa only [Real.norm_eq_abs, HolderSpace.sub_apply] using
        (abc.1 i j - abc'.1 i j).norm_apply_le p
    exact (h3.trans (h1.trans h2)).trans habc'.le
  let D := Matrix.of fun i j ↦ abc.1 i j p - abc'.1 i j p
  have hsum : ∑ i : ι, ∑ j : ι, |D i j| ≤ lam / 2 := by
    calc ∑ i : ι, ∑ j : ι, |D i j|
        ≤ ∑ _i : ι, ∑ _j : ι, r := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = (Fintype.card ι : ℝ) ^ 2 * r := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ((Fintype.card ι : ℝ) ^ 2 + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = lam / 2 := mul_div_cancel₀ (lam / 2) hden.ne'
  have hD : D.toQuadraticForm' ξ ≤ (lam / 2) * ‖ξ‖ ^ 2 :=
    (PDE.toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq D ξ).trans
      (mul_le_mul_of_nonneg_right
        ((PDE.norm_matrixBilinearForm_le_sum_abs D).trans hsum) (sq_nonneg ‖ξ‖))
  have hsplit : (Matrix.of fun i j ↦ abc.1 i j p) =
      (Matrix.of fun i j ↦ abc'.1 i j p) + D := by ext i j; simp [D]
  have hq : (Matrix.of fun i j ↦ abc.1 i j p).toQuadraticForm' ξ =
      (Matrix.of fun i j ↦ abc'.1 i j p).toQuadraticForm' ξ + D.toQuadraticForm' ξ := by
    rw [hsplit, Matrix.toQuadraticForm'_add, _root_.add_apply]
  linarith [ha_low p ξ]

/-- Continuous dependence in operator norm of `θ ↦ (euclideanCauchyDataL hα1.le (a θ) (b θ)
(c θ)).inverse` along any continuous family of pointwise uniformly elliptic Hölder coefficients on
a subset `S` of a topological space `Θ`. -/
theorem continuousOn_inverse_euclideanCauchyDataL {Θ : Type*} [TopologicalSpace Θ] {S : Set Θ}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : 0 < α) (hα1 : α < 1)
    {a : Θ → ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : Θ → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : Θ → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    (ha : ∀ i j, ContinuousOn (fun θ ↦ a θ i j) S)
    (hb : ∀ i, ContinuousOn (fun θ ↦ b θ i) S)
    (hc : ContinuousOn c S)
    (hell : ∀ θ ∈ S, ∃ lam > 0, ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a θ i j p).toQuadraticForm' ξ) :
    ContinuousOn
      (fun θ ↦ (euclideanCauchyDataL (ht := ht) hα1.le (a θ) (b θ) (c θ)).inverse) S :=
  continuousOn_inverse_of_coeff_lipschitz (fun _ _ ↦ norm_euclideanCauchyDataL_sub_le hα1.le)
    ha hb hc fun θ hθ ↦ by
      obtain ⟨lam, hlam, ha_low⟩ := hell θ hθ
      exact isInvertible_euclideanCauchyDataL ht hα hα1 (a θ) (b θ) (c θ) hlam ha_low

/-- **Operator-norm continuity of the forward Cauchy inverse across the open domain of uniformly
elliptic Hölder coefficient tuples `(a, b, c)`.** -/
theorem continuousOn_inverse_euclideanCauchyDataL_coeff
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : 0 < α) (hα1 : α < 1) :
    ContinuousOn
      (fun abc :
          (ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) ×
            (ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) ×
              HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ ↦
        (euclideanCauchyDataL (ht := ht) hα1.le abc.1 abc.2.1 abc.2.2).inverse)
      {abc | ∃ lam > 0, ∀ p (ξ : EuclideanSpace ℝ ι),
        lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ abc.1 i j p).toQuadraticForm' ξ} :=
  continuousOn_inverse_euclideanCauchyDataL ht hα hα1
    (fun i j ↦ ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).continuousOn)
    (fun i ↦ ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousOn)
    (continuous_snd.comp continuous_snd).continuousOn (fun _ h ↦ h)

end ForwardCauchyIsomorphism

/-! ### Active Linear-in-Time Witness and Concrete Cauchy Inverse Evaluation -/

section LinearTimeWitness

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₀ t₁ : ℝ}

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

/-- Spatially homogeneous linear-in-time profile `p ↦ p.time - t₀` in
`ParabolicC2HolderSpace α E ℝ ht`, with vanishing spatial derivatives, vanishing initial trace at
`t₀`, and unit constant time derivative `HolderSpace.const 1`. -/
def linearTime (ht : t₀ < t₁) : ParabolicC2HolderSpace α E ℝ ht :=
  let valBCF : slab (E := E) t₀ t₁ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := E) t₀ t₁ ↦ (p : ParabolicSpaceTime E).time - t₀)
      ((continuous_time.comp continuous_subtypeVal).sub continuous_const) (t₁ - t₀)
      (fun p ↦ by
        have hp := mem_slab.mp p.property
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hp.1)]
        exact sub_le_sub_right hp.2 t₀)
  mk valBCF 0 0 (HolderSpace.const 1)
    (fun t x ↦ by
      have hconst : (fun y : E ↦ valBCF (slabMk y t)) = fun _ ↦ (t : ℝ) - t₀ :=
        funext fun y ↦ by simp [valBCF]
      rw [hconst]; simpa using hasFDerivAt_const (𝕜 := ℝ) ((t : ℝ) - t₀) x)
    (fun _ x ↦ by simpa using hasFDerivAt_const (𝕜 := ℝ) (0 : E →L[ℝ] ℝ) x)
    (fun x t ↦ by
      rw [HolderSpace.const_apply]
      refine ((hasDerivWithinAt_id (t : ℝ) (Icc t₀ t₁)).sub_const t₀).congr_of_mem
        (fun s hs ↦ ?_) t.property
      simp [timeExtension_def, projIcc_of_mem ht.le hs, valBCF])

/-- Definitional unfolding of `linearTime` as the function `p ↦ p.time - t₀` on the slab. -/
theorem linearTime_def (ht : t₀ < t₁) :
    (linearTime (α := α) (E := E) ht : slab (E := E) t₀ t₁ → ℝ) =
      fun p : slab (E := E) t₀ t₁ ↦ (p : ParabolicSpaceTime E).time - t₀ := by
  ext p; rw [linearTime, mk_apply]; simp

/-- Pointwise evaluation of `linearTime` at a slab point `p`. -/
@[simp, grind =] theorem linearTime_apply (ht : t₀ < t₁) (p : slab (E := E) t₀ t₁) :
    linearTime (α := α) (E := E) ht p = (p : ParabolicSpaceTime E).time - t₀ :=
  congrFun (linearTime_def ht) p

/-- The first spatial Fréchet derivative of `linearTime` vanishes identically. -/
@[simp] theorem spatialFDerivL_linearTime (ht : t₀ < t₁) :
    spatialFDerivL (linearTime (α := α) (E := E) ht) = 0 := spatialFDerivL_mk _ _ _ _ _ _ _

/-- The second spatial Fréchet derivative of `linearTime` vanishes identically. -/
@[simp] theorem spatialSecondFDerivL_linearTime (ht : t₀ < t₁) :
    spatialSecondFDerivL (linearTime (α := α) (E := E) ht) = 0 :=
  spatialSecondFDerivL_mk _ _ _ _ _ _ _

/-- The time derivative of `linearTime` is the constant `1` in `HolderSpace`. -/
@[simp] theorem timeDerivL_linearTime (ht : t₀ < t₁) :
    timeDerivL (linearTime (α := α) (E := E) ht) = HolderSpace.const 1 :=
  timeDerivL_mk _ _ _ _ _ _ _

/-- The initial spatial trace of `linearTime` at `t₀` vanishes identically. -/
@[simp] theorem spatialTrace_linearTime_left (ht : t₀ < t₁) :
    spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ (linearTime (α := α) (E := E) ht) = 0 := by
  ext x; simp

end LinearTimeWitness

section ConcreteEvaluation

variable {α : ℝ≥0}

/-- For any uniformly elliptic variable-coefficient operator `P_{a,b,0}` with vanishing
zeroth-order term `c = 0`, the Cauchy inverse evaluated on unit constant forcing and zero initial
datum `(HolderSpace.const 1, 0)` equals `linearTime ht` (`(x, t) ↦ t - t₀`). -/
theorem euclideanCauchyDataCLE_symm_const_one_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : 0 < α) (hα1 : α < 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    (euclideanCauchyDataCLE ht hα hα1 a b 0 hlam ha_low).symm (HolderSpace.const 1, 0) =
      linearTime ht := by
  refine (euclideanCauchyDataCLE_symm_eq_iff ht hα hα1 a b 0 hlam ha_low
    (HolderSpace.const 1) 0 (linearTime ht)).mpr ⟨?_, spatialTrace_linearTime_left ht⟩
  ext p; simp

/-- Concrete evaluation witness on `EuclideanSpace ℝ (Fin 1) × [0, 1]` (`0 < α < 1`): for the
standard heat operator `∂ₜ - Δ`, `euclideanCauchyDataCLE` maps `(HolderSpace.const 1, 0)` under
`.symm` to the strictly nonzero linear-in-time solution `p ↦ p.time`. -/
theorem euclideanCauchyDataCLE_symm_fin_one_unit_slab (hα : 0 < α) (hα1 : α < 1) :
    let E := EuclideanSpace ℝ (Fin 1)
    let a : Fin 1 → Fin 1 → HolderSpace α (slab (E := E) 0 1) ℝ :=
      fun i j ↦ HolderSpace.const ((1 : Matrix (Fin 1) (Fin 1) ℝ) i j)
    have ha_low : ∀ p (ξ : E), 1 * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ :=
      fun p ξ ↦ by
        have hI : (Matrix.of fun i j ↦ a i j p) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; simp [a]
        rw [hI, PDE.toQuadraticForm'_one, one_mul]
    let u := (euclideanCauchyDataCLE zero_lt_one hα hα1 a 0 0 zero_lt_one ha_low).symm
      (HolderSpace.const 1, 0)
    (∀ p : slab (E := E) 0 1, u p = (p : ParabolicSpaceTime E).time) ∧ 0 < ‖u‖ := by
  intro E a ha_low u
  have hu_eq : u = linearTime zero_lt_one :=
    euclideanCauchyDataCLE_symm_const_one_zero zero_lt_one hα hα1 a 0 zero_lt_one ha_low
  refine ⟨fun p ↦ by rw [hu_eq, linearTime_apply, sub_zero], ?_⟩
  let p₁ : slab (E := E) 0 1 := slabMk 0 ⟨1, right_mem_Icc.2 zero_le_one⟩
  have hp₁ : (1 : ℝ) = |u p₁| := by rw [hu_eq, linearTime_apply]; simp [p₁]
  have hval : |u p₁| ≤ ‖valueL u‖ := by
    simpa [Real.norm_eq_abs] using (valueL u).norm_coe_le_norm p₁
  linarith [norm_valueL_le u]

end ConcreteEvaluation

end TauCeti.ParabolicC2HolderSpace

end
