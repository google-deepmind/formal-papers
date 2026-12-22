module

public import PaperLib.Analysis.PDE.FractionalHeat.Defs

import PaperLib.Analysis.FractionalEvolution.HalfLaplacian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Cauchy Principal-Value Half-Laplacian: Tail Duality, Symmetries, and Kernel Evaluations

Analytical theory of the one-dimensional Cauchy principal-value half-Laplacian `(-Δ)_{PV}^{1/2}`
on `ℝ`:

1. **Weighted Cauchy tail characterization and algebraic symmetries**: equivalence between exterior
   singular integrability on `pvExterior1D x ε` and `MemCauchyTail1D`, linearity, Euclidean
   symmetries, and the derivative-free global extremum principle.
2. **Folded second-difference identity, `C²` compact uniformity, and truncated Fubini symmetry**:
   folded representation of `truncHalfLaplacian1D` on `(ε, ∞)`, passage to `(0, ∞)` and `ℝ`,
   compact uniform convergence and continuity for `C²` profiles in `MemCauchyTail1D`, and truncated
   `L²`-symmetry against Cauchy-decaying test functions.
3. **Explicit evaluations on the Cauchy–Poisson kernel and its logarithm**: fundamental-solution
   identity `(-Δ)_{PV}^{1/2} (k(· - y₀, t))(x) = -∂_t k(x - y₀, t)` and the sharp logarithmic
   evaluation `-(-Δ)_{PV}^{1/2} (log k(· - y₀, t))(x) = -2 t / (t² + (x - y₀)²) ≥ -2 / t`.

## Main declarations

* `PaperLib.PDE.LocallyIntegrable.forall_integrableOn_pvExterior1D_iff_one`,
  `PaperLib.PDE.LocallyIntegrable.integrableOn_pvExterior1D_one_iff_memCauchyTail1D`,
  `PaperLib.PDE.LocallyIntegrable.forall_integrableOn_pvExterior1D_iff_memCauchyTail1D`
* `PaperLib.PDE.HasPVHalfLaplacian1DAt.add`, `PaperLib.PDE.HasPVHalfLaplacian1DAt.sub`,
  `PaperLib.PDE.HasPVHalfLaplacian1DAt.neg`, `PaperLib.PDE.HasPVHalfLaplacian1DAt.const_mul`,
  `PaperLib.PDE.HasPVHalfLaplacian1DAt.comp_add_right`,
  `PaperLib.PDE.HasPVHalfLaplacian1DAt.comp_neg`,
  `PaperLib.PDE.HasPVHalfLaplacian1DAt.comp_mul_left`,
  `PaperLib.PDE.HasPVHalfLaplacian1DAt.comp_div_right`,
  `PaperLib.PDE.HasPVHalfLaplacian1DAt.nonneg_of_isMaxOn_univ`,
  `PaperLib.PDE.HasPVHalfLaplacian1DAt.nonpos_of_isMinOn_univ`
* `PaperLib.PDE.truncHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi`,
  `PaperLib.PDE.hasPVHalfLaplacian1DAt_of_integrableOn_secondDiff`,
  `PaperLib.PDE.hasPVHalfLaplacian1DAt_univ_of_integrableOn_secondDiff`,
  `PaperLib.PDE.ContDiff.integrableOn_secondDiff_of_memCauchyTail1D`,
  `PaperLib.PDE.ContDiff.hasPVHalfLaplacian1DAt_of_memCauchyTail1D`,
  `PaperLib.PDE.ContDiff.hasUniformPVHalfLaplacian1DOn_of_isCompact`,
  `PaperLib.PDE.ContDiff.continuous_pvHalfLaplacian1D_of_memCauchyTail1D`,
  `PaperLib.PDE.integrable_truncHalfLaplacian1D_mul`,
  `PaperLib.PDE.integrable_mul_truncHalfLaplacian1D`,
  `PaperLib.PDE.integral_truncHalfLaplacian1D_mul_eq`
* `PaperLib.PDE.hasDerivAt_cauchyHeatKernel1D_time`,
  `PaperLib.PDE.hasPVHalfLaplacian1DAt_cauchyHeatKernel1D`,
  `PaperLib.PDE.hasPVHalfLaplacian1DAt_cauchyHeatKernel1D_neg_deriv`,
  `PaperLib.PDE.pvHalfLaplacian1D_cauchyHeatKernel1D`,
  `PaperLib.PDE.memCauchyTail1D_log_one_add_sq`,
  `PaperLib.PDE.integral_Ioi_secondDiff_log_one_add_sq`,
  `PaperLib.PDE.hasPVHalfLaplacian1DAt_log_cauchyHeatKernel1D`,
  `PaperLib.PDE.pvHalfLaplacian1D_log_cauchyHeatKernel1D`,
  `PaperLib.PDE.neg_pvHalfLaplacian1D_log_cauchyHeatKernel1D_ge`,
  `PaperLib.PDE.neg_pvHalfLaplacian1D_log_cauchyHeatKernel1D_eq_iff`

## References

* Mateusz Dembny, Mikołaj Sierżęga, *A sharp Harnack bound for a nonlocal heat equation*,
  arXiv:2303.08186 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Set
open scoped Topology ContDiff

/-! ### 1. Exterior ray integrals and weighted Cauchy tail equivalence -/

section TailAndAlgebra

private lemma integrableOn_Ioi_inv_sq_pv {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun h : ℝ ↦ (h ^ 2)⁻¹) (Ioi ε) volume :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hε).congr_fun
    (fun h hh ↦ by
      dsimp only
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hε.trans hh).le,
        Real.rpow_natCast]) measurableSet_Ioi

private lemma integral_Ioi_inv_sq_pv {ε : ℝ} (hε : 0 < ε) :
    ∫ h : ℝ in Ioi ε, (h ^ 2)⁻¹ = ε⁻¹ := by
  have hcongr : ∫ h : ℝ in Ioi ε, (h ^ 2)⁻¹ = ∫ h : ℝ in Ioi ε, h ^ (-2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun h hh ↦ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hε.trans hh).le,
        Real.rpow_natCast]
  rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hε,
    show (-2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]; ring

private lemma indicator_Ioi_add_eq (g : ℝ → ℝ) (x ε : ℝ) :
    (fun h ↦ (Ioi (x + ε)).indicator g (x + h)) = (Ioi ε).indicator (fun h ↦ g (x + h)) := by
  ext h; by_cases hh : ε < h
  · rw [indicator_of_mem (show x + h ∈ Ioi (x + ε) by simp only [mem_Ioi]; linarith),
      indicator_of_mem hh]
  · rw [indicator_of_notMem (show x + h ∉ Ioi (x + ε) by simp only [mem_Ioi]; linarith),
      indicator_of_notMem hh]

private lemma indicator_Iio_sub_eq (g : ℝ → ℝ) (x ε : ℝ) :
    (fun h ↦ (Iio (x - ε)).indicator g (x - h)) = (Ioi ε).indicator (fun h ↦ g (x - h)) := by
  ext h; by_cases hh : ε < h
  · rw [indicator_of_mem (show x - h ∈ Iio (x - ε) by simp only [mem_Iio]; linarith),
      indicator_of_mem hh]
  · rw [indicator_of_notMem (show x - h ∉ Iio (x - ε) by simp only [mem_Iio]; linarith),
      indicator_of_notMem hh]

private lemma integrableOn_Ioi_comp_add (g : ℝ → ℝ) (x ε : ℝ) :
    IntegrableOn (fun h ↦ g (x + h)) (Ioi ε) volume ↔ IntegrableOn g (Ioi (x + ε)) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi,
    ← indicator_Ioi_add_eq]
  exact ⟨fun h ↦ by simpa using h.comp_add_left (-x), fun h ↦ h.comp_add_left x⟩

private lemma setIntegral_Ioi_add_eq (g : ℝ → ℝ) (x ε : ℝ) :
    ∫ y in Ioi (x + ε), g y = ∫ h in Ioi ε, g (x + h) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← indicator_Ioi_add_eq, integral_add_left_eq_self]

private lemma integrableOn_Ioi_comp_sub (g : ℝ → ℝ) (x ε : ℝ) :
    IntegrableOn (fun h ↦ g (x - h)) (Ioi ε) volume ↔ IntegrableOn g (Iio (x - ε)) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Iio,
    ← indicator_Iio_sub_eq]
  exact ⟨fun h ↦ by simpa [sub_sub_cancel] using h.comp_sub_left x, fun h ↦ h.comp_sub_left x⟩

private lemma setIntegral_Iio_sub_eq (g : ℝ → ℝ) (x ε : ℝ) :
    ∫ y in Iio (x - ε), g y = ∫ h in Ioi ε, g (x - h) := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← indicator_Iio_sub_eq, integral_sub_left_eq_self]

private lemma integrableOn_inv_sq_pvExterior1D {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (|x - y| ^ 2)⁻¹) (pvExterior1D x ε) volume := by
  rw [pvExterior1D_eq_union hε.le x]
  exact (((integrableOn_Ioi_comp_sub _ x ε).mp ((integrableOn_Ioi_inv_sq_pv hε).congr_fun
    (fun h _ ↦ by rw [sq_abs, show x - (x - h) = h by ring]) measurableSet_Ioi)).union
    ((integrableOn_Ioi_comp_add _ x ε).mp ((integrableOn_Ioi_inv_sq_pv hε).congr_fun
    (fun h _ ↦ by rw [sq_abs, show x - (x + h) = -h by ring, neg_sq]) measurableSet_Ioi)))

private lemma setIntegral_inv_sq_pvExterior1D {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ y : ℝ in pvExterior1D x ε, (|x - y| ^ 2)⁻¹ = 2 / ε := by
  have hint := integrableOn_inv_sq_pvExterior1D hε x
  rw [pvExterior1D_eq_union hε.le x] at hint ⊢
  have h1 : ∫ h : ℝ in Ioi ε, (|x - (x - h)| ^ 2)⁻¹ = ∫ h : ℝ in Ioi ε, (h ^ 2)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ by
      rw [sq_abs, show x - (x - h) = h by ring]
  have h2 : ∫ h : ℝ in Ioi ε, (|x - (x + h)| ^ 2)⁻¹ = ∫ h : ℝ in Ioi ε, (h ^ 2)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ by
      rw [sq_abs, show x - (x + h) = -h by ring, neg_sq]
  rw [setIntegral_union (disjoint_Iio_Ioi_pvExterior1D hε.le x) measurableSet_Ioi
      (hint.mono_set subset_union_left) (hint.mono_set subset_union_right),
    setIntegral_Iio_sub_eq, setIntegral_Ioi_add_eq, h1, h2, integral_Ioi_inv_sq_pv hε]
  ring

private lemma integrableOn_pvDiff_iff_integrableOn_div_sq {f : ℝ → ℝ} {x ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume ↔
      IntegrableOn (fun y ↦ f y / |x - y| ^ 2) (pvExterior1D x ε) volume := by
  have hconst : IntegrableOn (fun y ↦ f x / |x - y| ^ 2) (pvExterior1D x ε) volume :=
    ((integrableOn_inv_sq_pvExterior1D hε x).const_mul (f x)).congr
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv (f x) (|x - y| ^ 2)).symm)
  exact ⟨fun h ↦ (hconst.sub h).congr_fun
      (fun y _ ↦ by dsimp only [Pi.sub_apply]; ring) (measurableSet_pvExterior1D x ε),
    fun h ↦ (hconst.sub h).congr_fun
      (fun y _ ↦ by dsimp only [Pi.sub_apply]; ring) (measurableSet_pvExterior1D x ε)⟩

private lemma inv_sq_sub_le_inv_one_add_sq {x y ε : ℝ} (hε : 0 < ε)
    (hy : y ∈ pvExterior1D x ε) :
    (|x - y| ^ 2)⁻¹ ≤ ((1 + 2 * x ^ 2 + 2 * ε ^ 2) / ε ^ 2) * (1 + y ^ 2)⁻¹ := by
  rw [mem_pvExterior1D] at hy
  have hpos_xy : 0 < |x - y| ^ 2 := sq_pos_of_pos (hε.trans hy)
  have hsq : ε ^ 2 < (x - y) ^ 2 := by nlinarith [sq_abs (x - y)]
  have hident : ε ^ 2 * (1 + y ^ 2) ≤ (1 + 2 * x ^ 2 + 2 * ε ^ 2) * |x - y| ^ 2 := by
    rw [sq_abs]
    have hdiff : (1 + 2 * x ^ 2 + 2 * ε ^ 2) * (x - y) ^ 2 - ε ^ 2 * (1 + y ^ 2) =
        (1 + 2 * x ^ 2) * ((x - y) ^ 2 - ε ^ 2) + ε ^ 2 * (2 * x - y) ^ 2 := by ring
    have h1 : 0 ≤ (1 + 2 * x ^ 2) * ((x - y) ^ 2 - ε ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    linarith [hdiff, mul_nonneg (sq_nonneg ε) (sq_nonneg (2 * x - y))]
  rw [inv_eq_one_div, inv_eq_one_div, div_mul_div_comm, mul_one,
    div_le_div_iff₀ hpos_xy (by positivity)]
  linarith

private lemma MemCauchyTail1D.integrableOn_div_sq_pvExterior1D {f : ℝ → ℝ}
    (htail : MemCauchyTail1D f) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ f y / |x - y| ^ 2) (pvExterior1D x ε) volume := by
  have hmeas_inv : Measurable (fun y : ℝ ↦ (|x - y| ^ 2)⁻¹) :=
    (((continuous_const.sub continuous_id).abs.pow 2).measurable).inv
  have hmeas : AEStronglyMeasurable (fun y ↦ f y / |x - y| ^ 2)
      (volume.restrict (pvExterior1D x ε)) :=
    ((htail.aestronglyMeasurable.mul hmeas_inv.aestronglyMeasurable).congr
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv (f y) (|x - y| ^ 2)).symm)).restrict
  refine ((htail.integrable.norm.const_mul ((1 + 2 * x ^ 2 + 2 * ε ^ 2) / ε ^ 2)
    ).integrableOn).mono' hmeas
    (ae_restrict_of_forall_mem (measurableSet_pvExterior1D x ε) fun y hy ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < 1 + y ^ 2)]
  exact (mul_le_mul_of_nonneg_left (inv_sq_sub_le_inv_one_add_sq hε hy)
    (abs_nonneg (f y))).trans_eq (by ring)

private lemma MemCauchyTail1D.integrableOn_pvExterior1D {f : ℝ → ℝ}
    (htail : MemCauchyTail1D f) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume :=
  (integrableOn_pvDiff_iff_integrableOn_div_sq hε).mpr
    (htail.integrableOn_div_sq_pvExterior1D x hε)

private lemma memCauchyTail1D_of_integrableOn_pvExterior1D_one {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {x : ℝ}
    (h1 : IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x 1) volume) :
    MemCauchyTail1D f := by
  rw [memCauchyTail1D_iff, ← integrableOn_univ]
  have huniv : Icc (x - 1) (x + 1) ∪ pvExterior1D x 1 = (univ : Set ℝ) := by
    ext y; simp only [mem_union, mem_Icc, mem_pvExterior1D, mem_univ, iff_true]
    rcases le_or_gt |x - y| 1 with hle | hgt
    · rw [abs_le] at hle; exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr hgt
  rw [← huniv]
  have hinv : Continuous (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity
  refine IntegrableOn.union
    (((hf.integrableOn_isCompact isCompact_Icc).mul_continuousOn hinv.continuousOn
      isCompact_Icc).congr_fun (fun y _ ↦ (div_eq_mul_inv (f y) (1 + y ^ 2)).symm)
      measurableSet_Icc) ?_
  have hf1 := (integrableOn_pvDiff_iff_integrableOn_div_sq zero_lt_one).mp h1
  have hmeas : AEStronglyMeasurable (fun y ↦ f y / (1 + y ^ 2))
      (volume.restrict (pvExterior1D x 1)) :=
    ((hf.aestronglyMeasurable.mul hinv.aestronglyMeasurable).congr
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv (f y) (1 + y ^ 2)).symm)).restrict
  refine (hf1.const_mul (2 + 2 * x ^ 2)).mono hmeas
    (ae_restrict_of_forall_mem (measurableSet_pvExterior1D x 1) fun y hy ↦ ?_)
  rw [mem_pvExterior1D] at hy
  have hpos_xy : 0 < |x - y| ^ 2 := sq_pos_of_pos (zero_lt_one.trans hy)
  have hpos_y : 0 < 1 + y ^ 2 := by positivity
  have hsq_le : |x - y| ^ 2 ≤ (2 + 2 * x ^ 2) * (1 + y ^ 2) := by
    rw [sq_abs]
    have hid : (2 + 2 * x ^ 2) * (1 + y ^ 2) - (x - y) ^ 2 =
        2 + 2 * x ^ 2 * y ^ 2 + (x + y) ^ 2 := by ring
    linarith [hid, show 0 ≤ 2 + 2 * x ^ 2 * y ^ 2 + (x + y) ^ 2 by positivity]
  have hinv_le : (1 + y ^ 2)⁻¹ ≤ (2 + 2 * x ^ 2) * (|x - y| ^ 2)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hpos_y hpos_xy]; linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos_y, div_eq_mul_inv, Real.norm_eq_abs, abs_mul,
    abs_div, abs_sq, abs_of_pos (by positivity : 0 < 2 + 2 * x ^ 2)]
  exact (mul_le_mul_of_nonneg_left hinv_le (abs_nonneg (f y))).trans_eq (by ring)

/-- For a locally integrable function `f : ℝ → ℝ`, integrability of `y ↦ (f x - f y) / |x - y|²` on
`pvExterior1D x 1` is equivalent to `MemCauchyTail1D f`. -/
theorem LocallyIntegrable.integrableOn_pvExterior1D_one_iff_memCauchyTail1D {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (x : ℝ) :
    IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x 1) volume ↔
      MemCauchyTail1D f :=
  ⟨memCauchyTail1D_of_integrableOn_pvExterior1D_one hf,
    fun htail ↦ htail.integrableOn_pvExterior1D x zero_lt_one⟩

/-- For a locally integrable function `f : ℝ → ℝ`, exterior singular integrability on
`pvExterior1D x ε` for every `ε > 0` is equivalent to `MemCauchyTail1D f`. -/
theorem LocallyIntegrable.forall_integrableOn_pvExterior1D_iff_memCauchyTail1D {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (x : ℝ) :
    (∀ ε > 0, IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume) ↔
      MemCauchyTail1D f :=
  ⟨fun h ↦ (LocallyIntegrable.integrableOn_pvExterior1D_one_iff_memCauchyTail1D hf x).mp
      (h 1 zero_lt_one),
    fun htail _ hε ↦ htail.integrableOn_pvExterior1D x hε⟩

/-- For a locally integrable function `f : ℝ → ℝ`, exterior singular integrability on
`pvExterior1D x ε` for every `ε > 0` is equivalent to exterior integrability at `ε = 1`. -/
theorem LocallyIntegrable.forall_integrableOn_pvExterior1D_iff_one {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (x : ℝ) :
    (∀ ε > 0, IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume) ↔
      IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x 1) volume :=
  (LocallyIntegrable.forall_integrableOn_pvExterior1D_iff_memCauchyTail1D hf x).trans
    (LocallyIntegrable.integrableOn_pvExterior1D_one_iff_memCauchyTail1D hf x).symm

/-! ### 2. Linearity, Euclidean symmetries, and global extremum principle -/

/-- Additivity of `truncHalfLaplacian1D` under exterior integrability. -/
theorem truncHalfLaplacian1D_add {ε : ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume)
    (hg : IntegrableOn (fun y ↦ (g x - g y) / |x - y| ^ 2) (pvExterior1D x ε) volume) :
    truncHalfLaplacian1D ε (fun y ↦ f y + g y) x =
      truncHalfLaplacian1D ε f x + truncHalfLaplacian1D ε g x := by
  rw [truncHalfLaplacian1D_def, truncHalfLaplacian1D_def, truncHalfLaplacian1D_def,
    show (fun y ↦ (f x + g x - (f y + g y)) / |x - y| ^ 2) =
      fun y ↦ (f x - f y) / |x - y| ^ 2 + (g x - g y) / |x - y| ^ 2 by ext y; ring,
    integral_add hf hg, mul_add]

/-- Subtractivity of `truncHalfLaplacian1D` under exterior integrability. -/
theorem truncHalfLaplacian1D_sub {ε : ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume)
    (hg : IntegrableOn (fun y ↦ (g x - g y) / |x - y| ^ 2) (pvExterior1D x ε) volume) :
    truncHalfLaplacian1D ε (fun y ↦ f y - g y) x =
      truncHalfLaplacian1D ε f x - truncHalfLaplacian1D ε g x := by
  rw [truncHalfLaplacian1D_def, truncHalfLaplacian1D_def, truncHalfLaplacian1D_def,
    show (fun y ↦ (f x - g x - (f y - g y)) / |x - y| ^ 2) =
      fun y ↦ (f x - f y) / |x - y| ^ 2 - (g x - g y) / |x - y| ^ 2 by ext y; ring,
    integral_sub hf hg, mul_sub]

/-- Negation equivariance of `truncHalfLaplacian1D`. -/
@[simp]
theorem truncHalfLaplacian1D_neg (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    truncHalfLaplacian1D ε (fun y ↦ -f y) x = -truncHalfLaplacian1D ε f x := by
  rw [truncHalfLaplacian1D_def, truncHalfLaplacian1D_def,
    show (fun y ↦ (-f x - -f y) / |x - y| ^ 2) = fun y ↦ -((f x - f y) / |x - y| ^ 2) by
      ext y; ring, integral_neg, mul_neg]

/-- Scalar multiplication homogeneity of `truncHalfLaplacian1D`. -/
@[simp]
theorem truncHalfLaplacian1D_const_mul (ε c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    truncHalfLaplacian1D ε (fun y ↦ c * f y) x = c * truncHalfLaplacian1D ε f x := by
  rw [truncHalfLaplacian1D_def, truncHalfLaplacian1D_def,
    show (fun y ↦ (c * f x - c * f y) / |x - y| ^ 2) =
      fun y ↦ c * ((f x - f y) / |x - y| ^ 2) by ext y; ring, integral_const_mul]; ring

/-- Invariance of `truncHalfLaplacian1D` under adding an additive constant. -/
@[simp]
theorem truncHalfLaplacian1D_add_const (ε : ℝ) (f : ℝ → ℝ) (c x : ℝ) :
    truncHalfLaplacian1D ε (fun y ↦ f y + c) x = truncHalfLaplacian1D ε f x := by
  rw [truncHalfLaplacian1D_def, truncHalfLaplacian1D_def]; congr 2; ext y; ring

/-- Invariance of `truncHalfLaplacian1D` under subtracting an additive constant. -/
@[simp]
theorem truncHalfLaplacian1D_sub_const (ε : ℝ) (f : ℝ → ℝ) (c x : ℝ) :
    truncHalfLaplacian1D ε (fun y ↦ f y - c) x = truncHalfLaplacian1D ε f x := by
  simp [sub_eq_add_neg]

private lemma indicator_pvExterior1D_add_right (f : ℝ → ℝ) (x h ε : ℝ) :
    (pvExterior1D x ε).indicator (fun y ↦ (f (x + h) - f (y + h)) / |x - y| ^ 2) =
      fun y ↦ (pvExterior1D (x + h) ε).indicator
        (fun z ↦ (f (x + h) - f z) / |x + h - z| ^ 2) (y + h) := by
  ext y; have hsub : x + h - (y + h) = x - y := by ring
  by_cases hy : y ∈ pvExterior1D x ε
  · rw [indicator_of_mem hy, indicator_of_mem (by rw [mem_pvExterior1D] at hy ⊢; rwa [hsub]), hsub]
  · rw [indicator_of_notMem hy, indicator_of_notMem (by rw [mem_pvExterior1D] at hy ⊢; rwa [hsub])]

/-- Spatial translation covariance `y ↦ f (y + h)` of `truncHalfLaplacian1D`. -/
@[simp]
theorem truncHalfLaplacian1D_comp_add_right (ε : ℝ) (f : ℝ → ℝ) (h x : ℝ) :
    truncHalfLaplacian1D ε (fun y ↦ f (y + h)) x = truncHalfLaplacian1D ε f (x + h) := by
  rw [truncHalfLaplacian1D_def, truncHalfLaplacian1D_def,
    ← integral_indicator (measurableSet_pvExterior1D x ε),
    ← integral_indicator (measurableSet_pvExterior1D (x + h) ε),
    indicator_pvExterior1D_add_right, integral_add_right_eq_self]

/-- Spatial translation covariance `y ↦ f (y - h)` of `truncHalfLaplacian1D`. -/
@[simp]
theorem truncHalfLaplacian1D_comp_sub_right (ε : ℝ) (f : ℝ → ℝ) (h x : ℝ) :
    truncHalfLaplacian1D ε (fun y ↦ f (y - h)) x = truncHalfLaplacian1D ε f (x - h) := by
  simp [sub_eq_add_neg]

private lemma indicator_pvExterior1D_neg (f : ℝ → ℝ) (x ε : ℝ) :
    (pvExterior1D x ε).indicator (fun y ↦ (f (-x) - f (-y)) / |x - y| ^ 2) =
      fun y ↦ (pvExterior1D (-x) ε).indicator
        (fun z ↦ (f (-x) - f z) / |-x - z| ^ 2) (-y) := by
  ext y; have habs : |-x - -y| = |x - y| := by rw [show -x - -y = -(x - y) by ring, abs_neg]
  by_cases hy : y ∈ pvExterior1D x ε
  · rw [indicator_of_mem hy, indicator_of_mem (by rw [mem_pvExterior1D] at hy ⊢; rwa [habs]), habs]
  · rw [indicator_of_notMem hy, indicator_of_notMem (by rw [mem_pvExterior1D] at hy ⊢; rwa [habs])]

/-- Spatial reflection covariance `y ↦ f (-y)` of `truncHalfLaplacian1D`. -/
@[simp]
theorem truncHalfLaplacian1D_comp_neg (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    truncHalfLaplacian1D ε (fun y ↦ f (-y)) x = truncHalfLaplacian1D ε f (-x) := by
  rw [truncHalfLaplacian1D_def, truncHalfLaplacian1D_def,
    ← integral_indicator (measurableSet_pvExterior1D x ε),
    ← integral_indicator (measurableSet_pvExterior1D (-x) ε),
    indicator_pvExterior1D_neg, integral_neg_eq_self]

private lemma indicator_pvExterior1D_mul_left {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) (x ε : ℝ) :
    (pvExterior1D x ε).indicator (fun y ↦ (f (c * x) - f (c * y)) / |x - y| ^ 2) =
      fun y ↦ c ^ 2 * (pvExterior1D (c * x) (c * ε)).indicator
        (fun z ↦ (f (c * x) - f z) / |c * x - z| ^ 2) (c * y) := by
  ext y; have habs : |c * x - c * y| = c * |x - y| := by rw [← mul_sub, abs_mul, abs_of_pos hc]
  by_cases hy : y ∈ pvExterior1D x ε
  · rw [indicator_of_mem hy, indicator_of_mem (by
        rw [mem_pvExterior1D] at hy ⊢; rw [habs]; exact mul_lt_mul_of_pos_left hy hc),
      habs, mul_pow]
    field_simp [hc.ne']
  · rw [indicator_of_notMem hy, indicator_of_notMem (by
        rw [mem_pvExterior1D] at hy ⊢; rw [habs]
        exact fun hlt ↦ hy (lt_of_mul_lt_mul_left hlt hc.le)), mul_zero]

/-- Positive dilation scaling of `truncHalfLaplacian1D` for `y ↦ f (c * y)` (`c > 0`). -/
theorem truncHalfLaplacian1D_comp_mul_left {c : ℝ} (hc : 0 < c) (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    truncHalfLaplacian1D ε (fun y ↦ f (c * y)) x = c * truncHalfLaplacian1D (c * ε) f (c * x) := by
  rw [truncHalfLaplacian1D_def, truncHalfLaplacian1D_def,
    ← integral_indicator (measurableSet_pvExterior1D x ε),
    ← integral_indicator (measurableSet_pvExterior1D (c * x) (c * ε)),
    indicator_pvExterior1D_mul_left hc, integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hc), smul_eq_mul]
  field_simp [hc.ne']

/-- Positive inverse-scale dilation of `truncHalfLaplacian1D` for `y ↦ f (y / c)` (`c > 0`). -/
theorem truncHalfLaplacian1D_comp_div_right {c : ℝ} (hc : 0 < c) (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    truncHalfLaplacian1D ε (fun y ↦ f (y / c)) x =
      c⁻¹ * truncHalfLaplacian1D (ε / c) f (x / c) := by
  rw [show (fun y ↦ f (y / c)) = fun y ↦ f (c⁻¹ * y) by ext y; ring_nf,
    truncHalfLaplacian1D_comp_mul_left (inv_pos.mpr hc)]
  simp only [div_eq_inv_mul]

/-- Closure of `HasPVHalfLaplacian1DAt` under pointwise addition. -/
theorem HasPVHalfLaplacian1DAt.add {f g : ℝ → ℝ} {x L₁ L₂ : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x L₁) (hg : HasPVHalfLaplacian1DAt g x L₂) :
    HasPVHalfLaplacian1DAt (fun y ↦ f y + g y) x (L₁ + L₂) := by
  rw [hasPVHalfLaplacian1DAt_iff]
  refine ⟨fun ε hε ↦ ((hf.integrableOn hε).add (hg.integrableOn hε)).congr_fun
      (fun y _ ↦ by dsimp only [Pi.add_apply]; ring) (measurableSet_pvExterior1D x ε),
    (hf.tendsto.add hg.tendsto).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (truncHalfLaplacian1D_add (hf.integrableOn hε) (hg.integrableOn hε)).symm

/-- Closure of `HasPVHalfLaplacian1DAt` under pointwise subtraction. -/
theorem HasPVHalfLaplacian1DAt.sub {f g : ℝ → ℝ} {x L₁ L₂ : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x L₁) (hg : HasPVHalfLaplacian1DAt g x L₂) :
    HasPVHalfLaplacian1DAt (fun y ↦ f y - g y) x (L₁ - L₂) := by
  rw [hasPVHalfLaplacian1DAt_iff]
  refine ⟨fun ε hε ↦ ((hf.integrableOn hε).sub (hg.integrableOn hε)).congr_fun
      (fun y _ ↦ by dsimp only [Pi.sub_apply]; ring) (measurableSet_pvExterior1D x ε),
    (hf.tendsto.sub hg.tendsto).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (truncHalfLaplacian1D_sub (hf.integrableOn hε) (hg.integrableOn hε)).symm

/-- Closure of `HasPVHalfLaplacian1DAt` under pointwise negation. -/
theorem HasPVHalfLaplacian1DAt.neg {f : ℝ → ℝ} {x L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x L) : HasPVHalfLaplacian1DAt (fun y ↦ -f y) x (-L) :=
  hasPVHalfLaplacian1DAt_iff.mpr ⟨fun ε hε ↦ (hf.integrableOn hε).neg.congr_fun
    (fun y _ ↦ by dsimp only [Pi.neg_apply]; ring) (measurableSet_pvExterior1D x ε),
    by simpa only [truncHalfLaplacian1D_neg] using hf.tendsto.neg⟩

/-- Closure of `HasPVHalfLaplacian1DAt` under scalar multiplication by a real constant. -/
theorem HasPVHalfLaplacian1DAt.const_mul {f : ℝ → ℝ} {x L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x L) (c : ℝ) :
    HasPVHalfLaplacian1DAt (fun y ↦ c * f y) x (c * L) :=
  hasPVHalfLaplacian1DAt_iff.mpr ⟨fun ε hε ↦ ((hf.integrableOn hε).const_mul c).congr
    (Eventually.of_forall fun y ↦ by dsimp only; ring),
    by simpa only [truncHalfLaplacian1D_const_mul] using hf.tendsto.const_mul c⟩

/-- Invariance of `HasPVHalfLaplacian1DAt` under adding a constant. -/
theorem HasPVHalfLaplacian1DAt.add_const {f : ℝ → ℝ} {x L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x L) (c : ℝ) : HasPVHalfLaplacian1DAt (fun y ↦ f y + c) x L := by
  simpa only [add_zero] using hf.add (hasPVHalfLaplacian1DAt_const c x)

/-- Invariance of `HasPVHalfLaplacian1DAt` under subtracting a constant. -/
theorem HasPVHalfLaplacian1DAt.sub_const {f : ℝ → ℝ} {x L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x L) (c : ℝ) : HasPVHalfLaplacian1DAt (fun y ↦ f y - c) x L := by
  simpa only [sub_zero] using hf.sub (hasPVHalfLaplacian1DAt_const c x)

/-- Spatial translation covariance of `HasPVHalfLaplacian1DAt` for `y ↦ f (y + h)`. -/
theorem HasPVHalfLaplacian1DAt.comp_add_right {f : ℝ → ℝ} {x h L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f (x + h) L) : HasPVHalfLaplacian1DAt (fun y ↦ f (y + h)) x L := by
  rw [hasPVHalfLaplacian1DAt_iff]
  refine ⟨fun ε hε ↦ ?_, by simpa only [truncHalfLaplacian1D_comp_add_right] using hf.tendsto⟩
  rw [← integrable_indicator_iff (measurableSet_pvExterior1D x ε), indicator_pvExterior1D_add_right]
  exact ((integrable_indicator_iff (measurableSet_pvExterior1D (x + h) ε)).mpr
    (hf.integrableOn hε)).comp_add_right h

/-- Spatial translation covariance of `HasPVHalfLaplacian1DAt` for `y ↦ f (y - h)`. -/
theorem HasPVHalfLaplacian1DAt.comp_sub_right {f : ℝ → ℝ} {x h L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f (x - h) L) : HasPVHalfLaplacian1DAt (fun y ↦ f (y - h)) x L := by
  simpa only [sub_eq_add_neg] using
    (show HasPVHalfLaplacian1DAt f (x + -h) L by simpa [sub_eq_add_neg] using hf).comp_add_right

/-- Spatial reflection covariance of `HasPVHalfLaplacian1DAt` for `y ↦ f (-y)`. -/
theorem HasPVHalfLaplacian1DAt.comp_neg {f : ℝ → ℝ} {x L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f (-x) L) : HasPVHalfLaplacian1DAt (fun y ↦ f (-y)) x L := by
  rw [hasPVHalfLaplacian1DAt_iff]
  refine ⟨fun ε hε ↦ ?_, by simpa only [truncHalfLaplacian1D_comp_neg] using hf.tendsto⟩
  rw [← integrable_indicator_iff (measurableSet_pvExterior1D x ε), indicator_pvExterior1D_neg]
  exact ((integrable_indicator_iff (measurableSet_pvExterior1D (-x) ε)).mpr
    (hf.integrableOn hε)).comp_neg

/-- Positive dilation homogeneity of degree `1` for `HasPVHalfLaplacian1DAt`: if `c > 0` and `f`
has principal-value half-Laplacian `L` at `c * x`, then `y ↦ f (c * y)` has principal-value
half-Laplacian `c * L` at `x`. -/
theorem HasPVHalfLaplacian1DAt.comp_mul_left {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} {x L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f (c * x) L) :
    HasPVHalfLaplacian1DAt (fun y ↦ f (c * y)) x (c * L) := by
  rw [hasPVHalfLaplacian1DAt_iff]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · rw [← integrable_indicator_iff (measurableSet_pvExterior1D x ε),
      indicator_pvExterior1D_mul_left hc]
    have hint := (integrable_indicator_iff (measurableSet_pvExterior1D (c * x) (c * ε))).mpr
      (hf.integrableOn (mul_pos hc hε))
    exact ((integrable_comp_smul_iff volume _ hc.ne').mpr hint).const_mul (c ^ 2)
  · have hcont : Continuous (fun ε : ℝ ↦ c * ε) := by fun_prop
    have hscale : Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_nhdsWithin_of_tendsto_nhds (by simpa only [mul_zero] using hcont.tendsto 0))
        (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ mul_pos hc hε)
    simpa only [Function.comp_def, truncHalfLaplacian1D_comp_mul_left hc] using
      (hf.tendsto.comp hscale).const_mul c

/-- Positive inverse-scale dilation for `HasPVHalfLaplacian1DAt`: if `c > 0` and `f` has
principal-value half-Laplacian `L` at `x / c`, then `y ↦ f (y / c)` has principal-value
half-Laplacian `c⁻¹ * L` at `x`. -/
theorem HasPVHalfLaplacian1DAt.comp_div_right {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} {x L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f (x / c) L) :
    HasPVHalfLaplacian1DAt (fun y ↦ f (y / c)) x (c⁻¹ * L) := by
  rw [show (fun y ↦ f (y / c)) = fun y ↦ f (c⁻¹ * y) by ext y; ring_nf]
  exact (show HasPVHalfLaplacian1DAt f (c⁻¹ * x) L by
    simpa [div_eq_inv_mul] using hf).comp_mul_left (inv_pos.mpr hc)

/-- Derivative-free global maximum principle: if `f y ≤ f x₀` for all `y : ℝ` and `f` admits the
principal-value half-Laplacian `L` at `x₀`, then `0 ≤ L`. -/
theorem HasPVHalfLaplacian1DAt.nonneg_of_forall_le {f : ℝ → ℝ} {x₀ L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x₀ L) (hmax : ∀ y, f y ≤ f x₀) : 0 ≤ L := by
  refine ge_of_tendsto hf.tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [truncHalfLaplacian1D_def]
  exact mul_nonneg (inv_nonneg.mpr Real.pi_nonneg)
    (integral_nonneg fun y ↦ div_nonneg (sub_nonneg.mpr (hmax y)) (sq_nonneg _))

/-- Derivative-free global maximum principle in `IsMaxOn` form. -/
theorem HasPVHalfLaplacian1DAt.nonneg_of_isMaxOn_univ {f : ℝ → ℝ} {x₀ L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x₀ L) (hmax : IsMaxOn f univ x₀) : 0 ≤ L :=
  hf.nonneg_of_forall_le fun y ↦ hmax (mem_univ y)

/-- Derivative-free global minimum principle: if `f x₀ ≤ f y` for all `y : ℝ` and `f` admits the
principal-value half-Laplacian `L` at `x₀`, then `L ≤ 0`. -/
theorem HasPVHalfLaplacian1DAt.nonpos_of_forall_ge {f : ℝ → ℝ} {x₀ L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x₀ L) (hmin : ∀ y, f x₀ ≤ f y) : L ≤ 0 :=
  neg_nonneg.mp (hf.neg.nonneg_of_forall_le fun y ↦ neg_le_neg (hmin y))

/-- Derivative-free global minimum principle in `IsMinOn` form. -/
theorem HasPVHalfLaplacian1DAt.nonpos_of_isMinOn_univ {f : ℝ → ℝ} {x₀ L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x₀ L) (hmin : IsMinOn f univ x₀) : L ≤ 0 :=
  hf.nonpos_of_forall_ge fun y ↦ hmin (mem_univ y)

end TailAndAlgebra

/-! ### 3. Folded second-difference identity, `C²` uniformity, and truncated Fubini symmetry -/

section SecondDiffAndSymmetry

private lemma integrableOn_Ioi_ray_parts {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} {x : ℝ}
    (hf : IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume) :
    IntegrableOn (fun h ↦ (f x - f (x - h)) / h ^ 2) (Ioi ε) volume ∧
      IntegrableOn (fun h ↦ (f x - f (x + h)) / h ^ 2) (Ioi ε) volume := by
  rw [pvExterior1D_eq_union hε.le x] at hf
  exact ⟨((integrableOn_Ioi_comp_sub (fun y ↦ (f x - f y) / |x - y| ^ 2) x ε).mpr
      (hf.mono_set subset_union_left)).congr_fun
      (fun h _ ↦ by dsimp only; rw [sq_abs, show x - (x - h) = h by ring]) measurableSet_Ioi,
    ((integrableOn_Ioi_comp_add (fun y ↦ (f x - f y) / |x - y| ^ 2) x ε).mpr
      (hf.mono_set subset_union_right)).congr_fun
      (fun h _ ↦ by dsimp only; rw [sq_abs, show x - (x + h) = -h by ring, neg_sq])
      measurableSet_Ioi⟩

private lemma integrableOn_Ioi_secondDiff_of_pvExterior1D {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} {x : ℝ}
    (hf : IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume) :
    IntegrableOn (fun h ↦ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) (Ioi ε) volume := by
  obtain ⟨hleft, hright⟩ := integrableOn_Ioi_ray_parts hε hf
  exact (hleft.add hright).neg.congr_fun
    (fun h _ ↦ by dsimp only [Pi.neg_apply, Pi.add_apply]; ring) measurableSet_Ioi

/-- Folded second-difference representation of `truncHalfLaplacian1D`: for `ε > 0` and exterior
integrability on `pvExterior1D x ε`,
`truncHalfLaplacian1D ε f x = -π⁻¹ * ∫ h in Ioi ε, (f (x + h) + f (x - h) - 2 * f x) / h²`. -/
theorem truncHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} {x : ℝ}
    (hf : IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume) :
    truncHalfLaplacian1D ε f x =
      -Real.pi⁻¹ * ∫ h in Ioi ε, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 := by
  obtain ⟨hleft_int, hright_int⟩ := integrableOn_Ioi_ray_parts hε hf
  have hf_union := hf; rw [pvExterior1D_eq_union hε.le x] at hf_union
  have h1 : ∫ h in Ioi ε, (f x - f (x - h)) / |x - (x - h)| ^ 2 =
      ∫ h in Ioi ε, (f x - f (x - h)) / h ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ by rw [sq_abs, show x - (x - h) = h by ring]
  have h2 : ∫ h in Ioi ε, (f x - f (x + h)) / |x - (x + h)| ^ 2 =
      ∫ h in Ioi ε, (f x - f (x + h)) / h ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ by
      rw [sq_abs, show x - (x + h) = -h by ring, neg_sq]
  rw [truncHalfLaplacian1D_def, pvExterior1D_eq_union hε.le x,
    setIntegral_union (disjoint_Iio_Ioi_pvExterior1D hε.le x) measurableSet_Ioi
      (hf_union.mono_set subset_union_left) (hf_union.mono_set subset_union_right),
    setIntegral_Iio_sub_eq, setIntegral_Ioi_add_eq, h1, h2, ← integral_add hleft_int hright_int,
    show (fun h ↦ (f x - f (x - h)) / h ^ 2 + (f x - f (x + h)) / h ^ 2) =
      fun h ↦ -((f (x + h) + f (x - h) - 2 * f x) / h ^ 2) by ext h; ring,
    integral_neg, mul_neg, neg_mul]

/-- If `f` is locally integrable with `MemCauchyTail1D f` and its symmetric second-difference
kernel is integrable on `(0, ∞)` at `x`, then `f` admits the Cauchy principal-value
half-Laplacian `-π⁻¹ * ∫ h in Ioi 0, (f (x + h) + f (x - h) - 2 * f x) / h²` at `x`. -/
theorem hasPVHalfLaplacian1DAt_of_integrableOn_secondDiff {f : ℝ → ℝ} {x : ℝ}
    (hf_loc : LocallyIntegrable f volume) (hf_tail : MemCauchyTail1D f)
    (hf_sd : IntegrableOn (fun h ↦ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) (Ioi 0) volume) :
    HasPVHalfLaplacian1DAt f x
      (-Real.pi⁻¹ * ∫ h in Ioi 0, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) := by
  have hext := (LocallyIntegrable.forall_integrableOn_pvExterior1D_iff_memCauchyTail1D hf_loc x).mpr
    hf_tail
  let sd : ℝ → ℝ := fun h ↦ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2
  have htend_ind : Tendsto (fun ε : ℝ ↦ ∫ h in Ioi 0, (Ioi ε).indicator sd h)
      (𝓝[>] 0) (𝓝 (∫ h in Ioi 0, sd h)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun h ↦ ‖sd h‖) ?_ ?_
      hf_sd.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with _ _
      exact hf_sd.aestronglyMeasurable.indicator measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with _ _
      exact Eventually.of_forall fun h ↦ norm_indicator_le_norm_self sd h
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun h hh ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hh] with ε hε using (indicator_of_mem hε.2 sd).symm
  rw [hasPVHalfLaplacian1DAt_iff]
  refine ⟨hext, (htend_ind.const_mul (-Real.pi⁻¹)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [truncHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi hε (hext ε hε),
    setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hε.le)]

private lemma neg_pi_inv_mul_integral_Ioi_eq_two_pi_inv {f : ℝ → ℝ} {x : ℝ}
    (hf_sd : IntegrableOn (fun h ↦ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) (Ioi 0) volume) :
    -Real.pi⁻¹ * ∫ h in Ioi 0, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ h : ℝ, (2 * f x - f (x + h) - f (x - h)) / h ^ 2 := by
  have hsd_eq : (fun h ↦ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) =
      FractionalEvolution.secondDiffKernel1D f x :=
    funext fun h ↦ (FractionalEvolution.secondDiffKernel1D_def f x h).symm
  have hint_univ := (FractionalEvolution.integrable_secondDiffKernel1D_iff_integrableOn_Ioi f x).mpr
    (hsd_eq ▸ hf_sd)
  have hbridge := FractionalEvolution.halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hint_univ
  rw [FractionalEvolution.halfLaplacian1D_def, ← hsd_eq, FractionalEvolution.fracLaplacian1D_def,
    FractionalEvolution.fracLaplacianConst1D_half] at hbridge
  have hcongr : (∫ h : ℝ, (2 * f x - f (x + h) - f (x - h)) / |h| ^ (1 + 2 * (1 / 2 : ℝ))) =
      ∫ h : ℝ, (2 * f x - f (x + h) - f (x - h)) / h ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun h ↦ by
      dsimp only; rw [show (1 + 2 * (1 / 2 : ℝ)) = 2 by norm_num, Real.rpow_two, sq_abs])
  rw [hcongr] at hbridge
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hbridge]; field_simp [hpi]

/-- Whole-line symmetric second-difference formula for `HasPVHalfLaplacian1DAt` under local
integrability, `MemCauchyTail1D f`, and second-difference integrability on `(0, ∞)`. -/
theorem hasPVHalfLaplacian1DAt_univ_of_integrableOn_secondDiff {f : ℝ → ℝ} {x : ℝ}
    (hf_loc : LocallyIntegrable f volume) (hf_tail : MemCauchyTail1D f)
    (hf_sd : IntegrableOn (fun h ↦ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) (Ioi 0) volume) :
    HasPVHalfLaplacian1DAt f x
      ((2 * Real.pi)⁻¹ * ∫ h : ℝ, (2 * f x - f (x + h) - f (x - h)) / h ^ 2) := by
  rw [← neg_pi_inv_mul_integral_Ioi_eq_two_pi_inv hf_sd]
  exact hasPVHalfLaplacian1DAt_of_integrableOn_secondDiff hf_loc hf_tail hf_sd

/-- Evaluation of `pvHalfLaplacian1D` as a folded integral on `(0, ∞)` when the second-difference
kernel is integrable. -/
theorem pvHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi {f : ℝ → ℝ} {x : ℝ}
    (hf_loc : LocallyIntegrable f volume) (hf_tail : MemCauchyTail1D f)
    (hf_sd : IntegrableOn (fun h ↦ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) (Ioi 0) volume) :
    pvHalfLaplacian1D f x =
      -Real.pi⁻¹ * ∫ h in Ioi 0, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 :=
  (hasPVHalfLaplacian1DAt_of_integrableOn_secondDiff hf_loc hf_tail hf_sd).pvHalfLaplacian1D_eq

/-- Evaluation of `pvHalfLaplacian1D` as a whole-line symmetric integral when the second-difference
kernel is integrable on `(0, ∞)`. -/
theorem pvHalfLaplacian1D_eq_two_pi_inv_mul_integral {f : ℝ → ℝ} {x : ℝ}
    (hf_loc : LocallyIntegrable f volume) (hf_tail : MemCauchyTail1D f)
    (hf_sd : IntegrableOn (fun h ↦ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) (Ioi 0) volume) :
    pvHalfLaplacian1D f x =
      (2 * Real.pi)⁻¹ * ∫ h : ℝ, (2 * f x - f (x + h) - f (x - h)) / h ^ 2 :=
  (hasPVHalfLaplacian1DAt_univ_of_integrableOn_secondDiff hf_loc hf_tail hf_sd).pvHalfLaplacian1D_eq

private lemma hasDerivAt_comp_const_add_sub {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x s : ℝ) :
    HasDerivAt (fun t ↦ g (x + t)) (deriv g (x + s)) s ∧
      HasDerivAt (fun t ↦ g (x - t)) (-deriv g (x - s)) s := by
  have h1 := (hg (x + s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add x)
  have h2 := (hg (x - s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub x)
  exact ⟨by simpa only [Function.comp_def, mul_one] using h1,
    (by simpa only [Function.comp_def] using h2 :
      HasDerivAt (fun t ↦ g (x - t)) (deriv g (x - s) * -1) s).congr_deriv (by ring)⟩

private lemma secondDiff_le_of_iteratedDeriv_two_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x h M : ℝ} (hh : 0 ≤ h) (hM : ∀ z ∈ Icc (x - h) (x + h), iteratedDeriv 2 f z ≤ M) :
    f (x + h) + f (x - h) - 2 * f x ≤ M * h ^ 2 := by
  have hf2 : ContDiff ℝ (1 + 1) f := hf
  have hdf : Differentiable ℝ f := (contDiff_succ_iff_deriv.mp hf2).1
  have hdd : Differentiable ℝ (deriv f) :=
    (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hf2).2.2).1
  have hit2 : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  let φ : ℝ → ℝ := fun s ↦ f (x + s) + f (x - s) - 2 * f x - M * s ^ 2
  let ψ : ℝ → ℝ := fun s ↦ deriv f (x + s) - deriv f (x - s) - 2 * M * s
  have hdφ : ∀ s, HasDerivAt φ (ψ s) s := fun s ↦ by
    obtain ⟨h1, h2⟩ := hasDerivAt_comp_const_add_sub hdf x s
    have h3 : HasDerivAt (fun t ↦ M * t ^ 2) (2 * M * s) s :=
      (((hasDerivAt_id' s).pow 2).const_mul M).congr_deriv (by simp; ring)
    exact (((h1.add h2).sub_const (2 * f x)).sub h3).congr_deriv (by ring)
  have hdψ : ∀ s, HasDerivAt ψ (deriv (deriv f) (x + s) + deriv (deriv f) (x - s) - 2 * M) s :=
    fun s ↦ by
      obtain ⟨h1, h2⟩ := hasDerivAt_comp_const_add_sub hdd x s
      have h3 : HasDerivAt (fun t ↦ 2 * M * t) (2 * M) s :=
        ((hasDerivAt_id' s).const_mul (2 * M)).congr_deriv (by ring)
      exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hψ_anti : AntitoneOn ψ (Icc 0 h) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 h)
      (fun s _ ↦ (hdψ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hdψ s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        have hs' := interior_subset hs; rw [(hdψ s).deriv, ← hit2]
        linarith [hM (x + s) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩,
          hM (x - s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩]
  have hφ_anti : AntitoneOn φ (Icc 0 h) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 h)
      (fun s _ ↦ (hdφ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hdφ s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        have hs' := interior_subset hs; rw [(hdφ s).deriv]
        have hle := hψ_anti ⟨le_rfl, hh⟩ hs' hs'.1
        rwa [show ψ 0 = 0 by simp [ψ]] at hle
  have hle := hφ_anti ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
  rw [show φ 0 = 0 by simp [φ]; ring] at hle; dsimp only [φ] at hle; linarith

private lemma abs_secondDiff_le_of_iteratedDeriv_two_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x h M : ℝ} (hh : 0 ≤ h) (hM : ∀ z ∈ Icc (x - h) (x + h), |iteratedDeriv 2 f z| ≤ M) :
    |f (x + h) + f (x - h) - 2 * f x| ≤ M * h ^ 2 := by
  refine abs_le.mpr ⟨?_, secondDiff_le_of_iteratedDeriv_two_le hf hh fun z hz ↦
    le_of_abs_le (hM z hz)⟩
  have hneg := secondDiff_le_of_iteratedDeriv_two_le (f := -f) hf.neg hh (x := x) (M := M)
    fun z hz ↦ by
      have hdn : deriv (-f) = -deriv f := funext fun _ ↦ deriv.neg
      have hit_eq : iteratedDeriv 2 f z = deriv (deriv f) z := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hdn, deriv.neg,
        ← hit_eq]
      exact neg_le.mpr (abs_le.mp (hM z hz)).1
  simp only [Pi.neg_apply] at hneg; linarith

private lemma exists_secondDiff_bound_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M ≥ 0, ∀ x ∈ Icc (-R) R, ∀ h ∈ Ioc (0 : ℝ) 1,
      |f (x + h) + f (x - h) - 2 * f x| ≤ M * h ^ 2 := by
  have hf2 : ContDiff ℝ (1 + 1) f := hf
  have hcont2 : Continuous (iteratedDeriv 2 f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hf2).2.2).2
  obtain ⟨z₀, _, hz₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by linarith, by linarith⟩ : (Icc (-(R + 1)) (R + 1)).Nonempty) hcont2.abs.continuousOn
  exact ⟨|iteratedDeriv 2 f z₀|, abs_nonneg _, fun x hx h hh ↦
    abs_secondDiff_le_of_iteratedDeriv_two_le hf hh.1.le fun z hz ↦
      hz₀ ⟨by linarith [hx.1, hh.2, hz.1], by linarith [hx.2, hh.2, hz.2]⟩⟩

/-- For any `C²` function `f : ℝ → ℝ` belonging to `MemCauchyTail1D`, the symmetric
second-difference kernel is Lebesgue integrable on `(0, ∞)` at every `x : ℝ`. -/
theorem ContDiff.integrableOn_secondDiff_of_memCauchyTail1D {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (htail : MemCauchyTail1D f) (x : ℝ) :
    IntegrableOn (fun h ↦ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) (Ioi 0) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_
    (integrableOn_Ioi_secondDiff_of_pvExterior1D zero_lt_one
      (htail.integrableOn_pvExterior1D x zero_lt_one))
  obtain ⟨M, _, hM⟩ := exists_secondDiff_bound_Icc hf (abs_nonneg x)
  have hcont : ContinuousOn (fun h ↦ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) (Ioc 0 1) :=
    ContinuousOn.div
      (((hf.continuous.comp (by fun_prop)).add
        (hf.continuous.comp (by fun_prop))).sub continuous_const).continuousOn
      (by fun_prop) fun _ hh ↦ (sq_pos_of_pos hh.1).ne'
  refine (integrableOn_const (C := M) measure_Ioc_lt_top.ne).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun h hh ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos hh.1)]
  exact hM x ⟨neg_abs_le x, le_abs_self x⟩ h hh

/-- Every `C²` function `f : ℝ → ℝ` in `MemCauchyTail1D` admits the pointwise Cauchy
principal-value half-Laplacian `pvHalfLaplacian1D f x` at every `x : ℝ`. -/
theorem ContDiff.hasPVHalfLaplacian1DAt_of_memCauchyTail1D {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (htail : MemCauchyTail1D f) (x : ℝ) :
    HasPVHalfLaplacian1DAt f x (pvHalfLaplacian1D f x) := by
  have h := hasPVHalfLaplacian1DAt_of_integrableOn_secondDiff hf.continuous.locallyIntegrable
    htail (ContDiff.integrableOn_secondDiff_of_memCauchyTail1D hf htail x)
  rwa [← h.pvHalfLaplacian1D_eq] at h

/-- For any `C²` function `f : ℝ → ℝ` in `MemCauchyTail1D` and any compact set `K ⊆ ℝ`,
`truncHalfLaplacian1D ε f` converges uniformly on `K` to `pvHalfLaplacian1D f` as `ε → 0⁺`. -/
theorem ContDiff.hasUniformPVHalfLaplacian1DOn_of_isCompact {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (htail : MemCauchyTail1D f) {K : Set ℝ} (hK : IsCompact K) :
    HasUniformPVHalfLaplacian1DOn f (pvHalfLaplacian1D f) K := by
  rw [hasUniformPVHalfLaplacian1DOn_iff]
  refine ⟨fun x _ _ hε ↦ htail.integrableOn_pvExterior1D x hε, ?_⟩
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  let R := max R₀ 0
  have hK_sub : K ⊆ Icc (-R) R := fun x hx ↦ by
    have hball : dist x 0 ≤ R₀ := hR₀ hx
    rw [Real.dist_eq, sub_zero] at hball; exact abs_le.mp (hball.trans (le_max_left R₀ 0))
  obtain ⟨M, _, hM⟩ := exists_secondDiff_bound_Icc hf (le_max_right R₀ 0)
  rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
  have htend_lin : Tendsto (fun ε : ℝ ↦ Real.pi⁻¹ * (M * ε)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.pi⁻¹ * (M * ε)) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, htend_lin.eventually (gt_mem_nhds hδ)]
    with ε hε hε_lt x hx
  have hsd_int := ContDiff.integrableOn_secondDiff_of_memCauchyTail1D hf htail x
  have hpv_eq := pvHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi
    hf.continuous.locallyIntegrable htail hsd_int
  have htr_eq := truncHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi hε.1
    (htail.integrableOn_pvExterior1D x hε.1)
  have hsplit : ∫ h in Ioi 0, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 =
      (∫ h in Ioc 0 ε, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) +
        ∫ h in Ioi ε, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 := by
    rw [← Ioc_union_Ioi_eq_Ioi hε.1.le]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hsd_int.mono_set Ioc_subset_Ioi_self) (hsd_int.mono_set (Ioi_subset_Ioi hε.1.le))
  have hbound_Ioc : ∀ h ∈ Ioc 0 ε, ‖(f (x + h) + f (x - h) - 2 * f x) / h ^ 2‖ ≤ M := fun h hh ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos hh.1)]
    exact hM x (hK_sub hx) h ⟨hh.1, hh.2.trans hε.2⟩
  have hint_le : ‖∫ h in Ioc 0 ε, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2‖ ≤ M * ε := by
    simpa [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hε.1.le] using
      norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hbound_Ioc
  rw [Real.dist_eq, show pvHalfLaplacian1D f x - truncHalfLaplacian1D ε f x =
      -Real.pi⁻¹ * ∫ h in Ioc 0 ε, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 by
      rw [hpv_eq, htr_eq, hsplit]; ring,
    abs_mul, abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos), ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.pi_nonneg)).trans_lt hε_lt

private lemma continuous_truncHalfLaplacian1D_of_continuous {f : ℝ → ℝ}
    (hf_cont : Continuous f) (htail : MemCauchyTail1D f) {ε : ℝ} (hε : 0 < ε) :
    Continuous (truncHalfLaplacian1D ε f) := by
  let F : ℝ → ℝ → ℝ := fun x y ↦ (pvExterior1D x ε).indicator (fun y ↦ f y / |x - y| ^ 2) y
  have hF_cont : Continuous (fun x ↦ ∫ y, F x y) := by
    rw [continuous_iff_continuousAt]; intro x₀
    let C₀ : ℝ := (1 + 2 * (|x₀| + 1) ^ 2 + 2 * ε ^ 2) / ε ^ 2
    refine MeasureTheory.continuousAt_of_dominated ?_ ?_ (htail.integrable.norm.const_mul C₀) ?_
    · refine Eventually.of_forall fun x ↦ ?_
      have hmeas_inv : Measurable (fun y : ℝ ↦ (|x - y| ^ 2)⁻¹) :=
        (((continuous_const.sub continuous_id).abs.pow 2).measurable).inv
      exact ((htail.aestronglyMeasurable.mul hmeas_inv.aestronglyMeasurable).congr
        (Eventually.of_forall fun y ↦ (div_eq_mul_inv (f y) (|x - y| ^ 2)).symm)).indicator
        (measurableSet_pvExterior1D x ε)
    · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
      refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ pvExterior1D x ε
      · dsimp only [F]; rw [indicator_of_mem hy, Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv]
        have hx_le : |x| ≤ |x₀| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hx; linarith [abs_sub_abs_le_abs_sub x x₀]
        have hx_sq : x ^ 2 ≤ (|x₀| + 1) ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
        have hC_le : (1 + 2 * x ^ 2 + 2 * ε ^ 2) / ε ^ 2 ≤ C₀ :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
        calc |f y| * (|x - y| ^ 2)⁻¹
            ≤ |f y| * (((1 + 2 * x ^ 2 + 2 * ε ^ 2) / ε ^ 2) * (1 + y ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (inv_sq_sub_le_inv_one_add_sq hε hy) (abs_nonneg _)
          _ ≤ |f y| * (C₀ * (1 + y ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hC_le (by positivity)) (abs_nonneg _)
          _ = C₀ * ‖f y / (1 + y ^ 2)‖ := by
              rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + y ^ 2)]; ring
      · dsimp only [F]; rw [indicator_of_notMem hy, norm_zero]
        exact mul_nonneg (by positivity) (norm_nonneg _)
    · have hnull : volume ({x₀ - ε, x₀ + ε} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
      have hne : |x₀ - y| ≠ ε := fun heq ↦ by
        rcases eq_or_eq_neg_of_abs_eq heq with h1 | h2
        · exact hy.1 (by linarith)
        · exact hy.2 (by linarith)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hopen : IsOpen {x : ℝ | |x - y| < ε} :=
          isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
        refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds hlt] with x hx
        exact indicator_of_notMem (by rw [mem_pvExterior1D, not_lt]; exact hx.le) _
      · have hopen : IsOpen {x : ℝ | ε < |x - y|} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
        have hc_at : ContinuousAt (fun x : ℝ ↦ f y / |x - y| ^ 2) x₀ :=
          ContinuousAt.div continuousAt_const
            ((continuous_id.sub continuous_const).abs.pow 2).continuousAt
            (pow_ne_zero 2 (hε.trans hgt).ne')
        refine hc_at.congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds hgt] with x hx
        exact indicator_of_mem (mem_pvExterior1D.mpr hx) _
  have heq : truncHalfLaplacian1D ε f = fun x ↦ Real.pi⁻¹ * (f x * (2 / ε) - ∫ y, F x y) := by
    ext x; rw [truncHalfLaplacian1D_def,
      show (fun y ↦ (f x - f y) / |x - y| ^ 2) =
        fun y ↦ f x * (|x - y| ^ 2)⁻¹ - f y / |x - y| ^ 2 by ext y; ring,
      integral_sub ((integrableOn_inv_sq_pvExterior1D hε x).const_mul (f x))
        (htail.integrableOn_div_sq_pvExterior1D x hε),
      integral_const_mul, setIntegral_inv_sq_pvExterior1D hε x,
      ← integral_indicator (measurableSet_pvExterior1D x ε)]
  rw [heq]; exact continuous_const.mul ((hf_cont.mul continuous_const).sub hF_cont)

/-- For any `C²` function `f : ℝ → ℝ` belonging to `MemCauchyTail1D`, the Cauchy principal-value
half-Laplacian `pvHalfLaplacian1D f` is continuous on `ℝ`. -/
theorem ContDiff.continuous_pvHalfLaplacian1D_of_memCauchyTail1D {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (htail : MemCauchyTail1D f) : Continuous (pvHalfLaplacian1D f) := by
  rw [continuous_iff_continuousAt]; intro x₀
  have hunif := (ContDiff.hasUniformPVHalfLaplacian1DOn_of_isCompact hf htail
    (isCompact_Icc (a := x₀ - 1) (b := x₀ + 1))).tendstoUniformlyOn
  exact (hunif.continuousOn ((Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦
    (continuous_truncHalfLaplacian1D_of_continuous hf.continuous htail hε).continuousOn
    ).frequently)).continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma nonneg_of_eta_bound {η : ℝ → ℝ} {C : ℝ}
    (hη_bound : ∀ x, |η x| ≤ C / (1 + x ^ 2)) : 0 ≤ C := by
  have h0 := hη_bound 0; norm_num at h0; exact (abs_nonneg _).trans h0

private lemma memCauchyTail1D_of_eta_bound {η : ℝ → ℝ} {C : ℝ}
    (hη_meas : AEStronglyMeasurable η volume)
    (hη_bound : ∀ x, |η x| ≤ C / (1 + x ^ 2)) : MemCauchyTail1D η :=
  MemCauchyTail1D.of_bounded hη_meas fun y ↦
    (hη_bound y).trans (div_le_self (nonneg_of_eta_bound hη_bound) (by linarith [sq_nonneg y]))

private lemma setIntegral_abs_eta_div_sq_le {η : ℝ → ℝ} {C ε : ℝ}
    (hη_meas : AEStronglyMeasurable η volume)
    (hη_bound : ∀ x, |η x| ≤ C / (1 + x ^ 2)) (hε : 0 < ε) (x : ℝ) :
    ∫ y in pvExterior1D x ε, |η y| / |x - y| ^ 2 ≤
      C * (2 / min (ε ^ 2) (1 / 4) * Real.pi + 8 / ε) / (1 + x ^ 2) := by
  have hC := nonneg_of_eta_bound hη_bound
  let δ : ℝ := min (ε ^ 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (sq_pos_of_pos hε) (by norm_num)
  have hη_tail := memCauchyTail1D_of_eta_bound hη_meas hη_bound
  have hη_int := hη_tail.abs.integrableOn_div_sq_pvExterior1D x hε
  have hmaj_int : IntegrableOn
      (fun y ↦ C / (1 + x ^ 2) * (2 / δ * (1 + y ^ 2)⁻¹ + 4 * (|x - y| ^ 2)⁻¹))
      (pvExterior1D x ε) volume :=
    ((integrable_inv_one_add_sq.integrableOn.const_mul (2 / δ)).add
      ((integrableOn_inv_sq_pvExterior1D hε x).const_mul 4)).const_mul (C / (1 + x ^ 2))
  have hmono : ∫ y in pvExterior1D x ε, |η y| / |x - y| ^ 2 ≤
      ∫ y in pvExterior1D x ε,
        C / (1 + x ^ 2) * (2 / δ * (1 + y ^ 2)⁻¹ + 4 * (|x - y| ^ 2)⁻¹) := by
    refine setIntegral_mono_on hη_int hmaj_int (measurableSet_pvExterior1D x ε) fun y hy ↦ ?_
    rw [mem_pvExterior1D] at hy
    have hxy_pos : 0 < |x - y| ^ 2 := sq_pos_of_pos (hε.trans hy)
    have hy_pos : 0 < 1 + y ^ 2 := by positivity
    have hx_pos : 0 < 1 + x ^ 2 := by positivity
    have hker : (1 + y ^ 2)⁻¹ * (|x - y| ^ 2)⁻¹ ≤
        (1 + x ^ 2)⁻¹ * (2 / δ * (1 + y ^ 2)⁻¹ + 4 * (|x - y| ^ 2)⁻¹) := by
      rcases le_or_gt |y| (|x| / 2) with hsmall | hlarge
      · have hdiff_abs : |x| / 2 ≤ |x - y| := by linarith [abs_sub_abs_le_abs_sub x y]
        have hsq1 : x ^ 2 / 4 ≤ |x - y| ^ 2 := by
          nlinarith [sq_abs x, sq_abs (x - y), abs_nonneg x, abs_nonneg (x - y)]
        have hsq2 : ε ^ 2 ≤ |x - y| ^ 2 := by nlinarith [sq_abs (x - y)]
        have hδ1 : δ ≤ ε ^ 2 := min_le_left _ _
        have hδ2 : δ * x ^ 2 ≤ x ^ 2 / 4 := by
          have hle : δ ≤ 1 / 4 := min_le_right _ _; nlinarith [sq_nonneg x]
        have hinv_xy : (|x - y| ^ 2)⁻¹ ≤ 2 / δ * (1 + x ^ 2)⁻¹ := by
          rw [inv_eq_one_div, inv_eq_one_div, div_mul_div_comm, mul_one,
            div_le_div_iff₀ hxy_pos (mul_pos hδ_pos hx_pos)]; linarith
        exact (mul_le_mul_of_nonneg_left hinv_xy (by positivity)).trans
          ((by ring : (1 + y ^ 2)⁻¹ * (2 / δ * (1 + x ^ 2)⁻¹) =
            (1 + x ^ 2)⁻¹ * (2 / δ * (1 + y ^ 2)⁻¹)).le.trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)))
      · have hsq : x ^ 2 / 4 ≤ y ^ 2 := by
          nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]
        have hinv_y : (1 + y ^ 2)⁻¹ ≤ 4 * (1 + x ^ 2)⁻¹ := by
          rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hy_pos hx_pos]; linarith
        exact (mul_le_mul_of_nonneg_right hinv_y (by positivity)).trans
          ((by ring : 4 * (1 + x ^ 2)⁻¹ * (|x - y| ^ 2)⁻¹ =
            (1 + x ^ 2)⁻¹ * (4 * (|x - y| ^ 2)⁻¹)).le.trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)))
    calc |η y| / |x - y| ^ 2
        ≤ (C / (1 + y ^ 2)) / |x - y| ^ 2 := div_le_div_of_nonneg_right (hη_bound y) hxy_pos.le
      _ = C * ((1 + y ^ 2)⁻¹ * (|x - y| ^ 2)⁻¹) := by ring
      _ ≤ C * ((1 + x ^ 2)⁻¹ * (2 / δ * (1 + y ^ 2)⁻¹ + 4 * (|x - y| ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left hker hC
      _ = C / (1 + x ^ 2) * (2 / δ * (1 + y ^ 2)⁻¹ + 4 * (|x - y| ^ 2)⁻¹) := by ring
  refine hmono.trans ?_
  rw [integral_const_mul, integral_add
      (integrable_inv_one_add_sq.integrableOn.const_mul (2 / δ))
      ((integrableOn_inv_sq_pvExterior1D hε x).const_mul 4),
    integral_const_mul, integral_const_mul, setIntegral_inv_sq_pvExterior1D hε x]
  have hpi_le : ∫ y in pvExterior1D x ε, (1 + y ^ 2)⁻¹ ≤ Real.pi := by
    rw [← integral_univ_inv_one_add_sq]
    exact setIntegral_le_integral integrable_inv_one_add_sq
      (Eventually.of_forall fun _ ↦ by positivity)
  have hsum_le : (2 / δ * ∫ y in pvExterior1D x ε, (1 + y ^ 2)⁻¹) + 4 * (2 / ε) ≤
      2 / δ * Real.pi + 8 / ε :=
    add_le_add (mul_le_mul_of_nonneg_left hpi_le (by positivity)) (le_of_eq (by ring))
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ C / (1 + x ^ 2))).trans_eq
    (by dsimp only [δ]; ring)

private def truncPairKernel (ε : ℝ) (f η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  {q : ℝ × ℝ | ε < |q.1 - q.2|}.indicator (fun q ↦ f q.1 * η q.2 / |q.1 - q.2| ^ 2) p

private lemma truncPairKernel_swap (ε : ℝ) (f η : ℝ → ℝ) (x y : ℝ) :
    truncPairKernel ε f η (y, x) = truncPairKernel ε η f (x, y) := by
  unfold truncPairKernel; have habs : |y - x| = |x - y| := abs_sub_comm y x
  by_cases hxy : ε < |x - y|
  · rw [indicator_of_mem (by simp only [Set.mem_ofPred_eq, habs]; exact hxy),
      indicator_of_mem hxy, habs, mul_comm (f y) (η x)]
  · rw [indicator_of_notMem (by simp only [Set.mem_ofPred_eq, habs]; exact hxy),
      indicator_of_notMem hxy]

private lemma integrable_truncPairKernel {f η : ℝ → ℝ} {C ε : ℝ}
    (hf : MemCauchyTail1D f) (hη_meas : AEStronglyMeasurable η volume)
    (hη_bound : ∀ x, |η x| ≤ C / (1 + x ^ 2)) (hε : 0 < ε) :
    Integrable (truncPairKernel ε f η) (volume.prod volume) := by
  have hη_tail := memCauchyTail1D_of_eta_bound hη_meas hη_bound
  have hS_open : IsOpen {q : ℝ × ℝ | ε < |q.1 - q.2|} :=
    isOpen_lt continuous_const (continuous_fst.sub continuous_snd).abs
  have hinv_meas : Measurable (fun q : ℝ × ℝ ↦ (|q.1 - q.2| ^ 2)⁻¹) :=
    (((continuous_fst.sub continuous_snd).abs.pow 2).measurable).inv
  have hK_meas : AEStronglyMeasurable (truncPairKernel ε f η) (volume.prod volume) := by
    unfold truncPairKernel
    exact (((hf.aestronglyMeasurable.comp_fst.mul hη_meas.comp_snd).mul
      hinv_meas.aestronglyMeasurable).congr
        (Eventually.of_forall fun q ↦ (div_eq_mul_inv (f q.1 * η q.2) (|q.1 - q.2| ^ 2)).symm)
      ).indicator hS_open.measurableSet
  rw [integrable_prod_iff hK_meas]; refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
  · have hslice : (fun y ↦ truncPairKernel ε f η (x, y)) =
        (pvExterior1D x ε).indicator (fun y ↦ f x * (η y / |x - y| ^ 2)) := by
      ext y; unfold truncPairKernel
      by_cases hy : y ∈ pvExterior1D x ε
      · rw [indicator_of_mem (mem_pvExterior1D.mp hy), indicator_of_mem hy, mul_div_assoc]
      · rw [indicator_of_notMem (mt mem_pvExterior1D.mpr hy), indicator_of_notMem hy]
    rw [hslice, integrable_indicator_iff (measurableSet_pvExterior1D x ε)]
    exact (hη_tail.integrableOn_div_sq_pvExterior1D x hε).const_mul (f x)
  · let M₀ : ℝ := C * (2 / min (ε ^ 2) (1 / 4) * Real.pi + 8 / ε)
    refine (hf.integrable.norm.const_mul M₀).mono' hK_meas.norm.integral_prod_right'
      (Eventually.of_forall fun x ↦ ?_)
    have hnorm_slice : (fun y ↦ ‖truncPairKernel ε f η (x, y)‖) =
        (pvExterior1D x ε).indicator (fun y ↦ |f x| * (|η y| / |x - y| ^ 2)) := by
      ext y; unfold truncPairKernel
      by_cases hy : y ∈ pvExterior1D x ε
      · rw [indicator_of_mem (mem_pvExterior1D.mp hy), indicator_of_mem hy, Real.norm_eq_abs,
          abs_div, abs_mul, abs_sq, mul_div_assoc]
      · rw [indicator_of_notMem (mt mem_pvExterior1D.mpr hy), indicator_of_notMem hy, norm_zero]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_slice,
      integral_indicator (measurableSet_pvExterior1D x ε), integral_const_mul]
    calc |f x| * ∫ y in pvExterior1D x ε, |η y| / |x - y| ^ 2
        ≤ |f x| * (M₀ / (1 + x ^ 2)) :=
          mul_le_mul_of_nonneg_left (setIntegral_abs_eta_div_sq_le hη_meas hη_bound hε x)
            (abs_nonneg _)
      _ = M₀ * ‖f x / (1 + x ^ 2)‖ := by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + x ^ 2)]; ring

private lemma integrable_mul_eta_aux {f η : ℝ → ℝ} {C : ℝ}
    (hf : MemCauchyTail1D f) (hη_meas : AEStronglyMeasurable η volume)
    (hη_bound : ∀ x, |η x| ≤ C / (1 + x ^ 2)) : Integrable (fun x ↦ f x * η x) volume := by
  refine (hf.integrable.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hη_meas)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hη_bound x) (abs_nonneg _)).trans_eq
    (by rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + x ^ 2)]; ring)

private lemma mul_truncHalfLaplacian1D_eq_pair {g : ℝ → ℝ} (hg : MemCauchyTail1D g)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ → ℝ) (x : ℝ) :
    h x * truncHalfLaplacian1D ε g x =
      Real.pi⁻¹ * (h x * g x * (2 / ε) - ∫ y, truncPairKernel ε h g (x, y)) := by
  have hslice : (fun y ↦ truncPairKernel ε h g (x, y)) =
      (pvExterior1D x ε).indicator (fun y ↦ h x * (g y / |x - y| ^ 2)) := by
    ext y; unfold truncPairKernel
    by_cases hy : y ∈ pvExterior1D x ε
    · rw [indicator_of_mem (mem_pvExterior1D.mp hy), indicator_of_mem hy, mul_div_assoc]
    · rw [indicator_of_notMem (mt mem_pvExterior1D.mpr hy), indicator_of_notMem hy]
  rw [truncHalfLaplacian1D_def,
    show (fun y ↦ (g x - g y) / |x - y| ^ 2) =
      fun y ↦ g x * (|x - y| ^ 2)⁻¹ - g y / |x - y| ^ 2 by ext y; ring,
    integral_sub ((integrableOn_inv_sq_pvExterior1D hε x).const_mul (g x))
      (hg.integrableOn_div_sq_pvExterior1D x hε),
    integral_const_mul, setIntegral_inv_sq_pvExterior1D hε x,
    hslice, integral_indicator (measurableSet_pvExterior1D x ε), integral_const_mul]; ring

/-- Lebesgue integrability of `x ↦ truncHalfLaplacian1D ε f x * η x` for `f` in
`MemCauchyTail1D` and `η` satisfying `|η x| ≤ C / (1 + x²)` (`ε > 0`). -/
theorem integrable_truncHalfLaplacian1D_mul {f η : ℝ → ℝ} {C ε : ℝ}
    (hf : MemCauchyTail1D f) (hη_meas : AEStronglyMeasurable η volume)
    (hη_bound : ∀ x, |η x| ≤ C / (1 + x ^ 2)) (hε : 0 < ε) :
    Integrable (fun x ↦ truncHalfLaplacian1D ε f x * η x) volume := by
  have hK := integrable_truncPairKernel hf hη_meas hη_bound hε
  have hdiag := (integrable_mul_eta_aux hf hη_meas hη_bound).mul_const (2 / ε)
  refine ((hdiag.sub hK.integral_prod_right).const_mul Real.pi⁻¹).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [mul_comm (truncHalfLaplacian1D ε f x) (η x), mul_truncHalfLaplacian1D_eq_pair hf hε η x,
    mul_comm (η x) (f x)]
  simp_rw [← truncPairKernel_swap ε f η x]

/-- Lebesgue integrability of `x ↦ f x * truncHalfLaplacian1D ε η x` for `f` in
`MemCauchyTail1D` and `η` satisfying `|η x| ≤ C / (1 + x²)` (`ε > 0`). -/
theorem integrable_mul_truncHalfLaplacian1D {f η : ℝ → ℝ} {C ε : ℝ}
    (hf : MemCauchyTail1D f) (hη_meas : AEStronglyMeasurable η volume)
    (hη_bound : ∀ x, |η x| ≤ C / (1 + x ^ 2)) (hε : 0 < ε) :
    Integrable (fun x ↦ f x * truncHalfLaplacian1D ε η x) volume := by
  have hK := integrable_truncPairKernel hf hη_meas hη_bound hε
  have hdiag := (integrable_mul_eta_aux hf hη_meas hη_bound).mul_const (2 / ε)
  refine ((hdiag.sub hK.integral_prod_left).const_mul Real.pi⁻¹).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.sub_apply]
  exact (mul_truncHalfLaplacian1D_eq_pair (memCauchyTail1D_of_eta_bound hη_meas hη_bound)
    hε f x).symm

/-- Truncated Fubini symmetry of `truncHalfLaplacian1D`: for `f` in `MemCauchyTail1D`,
measurable `η` with `|η x| ≤ C / (1 + x²)`, and `ε > 0`,
`∫ x, truncHalfLaplacian1D ε f x * η x = ∫ x, f x * truncHalfLaplacian1D ε η x`. -/
theorem integral_truncHalfLaplacian1D_mul_eq {f η : ℝ → ℝ} {C ε : ℝ}
    (hf : MemCauchyTail1D f) (hη_meas : AEStronglyMeasurable η volume)
    (hη_bound : ∀ x, |η x| ≤ C / (1 + x ^ 2)) (hε : 0 < ε) :
    ∫ x, truncHalfLaplacian1D ε f x * η x = ∫ x, f x * truncHalfLaplacian1D ε η x := by
  have hK := integrable_truncPairKernel hf hη_meas hη_bound hε
  have hdiag := (integrable_mul_eta_aux hf hη_meas hη_bound).mul_const (2 / ε)
  have hlhs : (fun x ↦ truncHalfLaplacian1D ε f x * η x) =
      fun x ↦ Real.pi⁻¹ * (f x * η x * (2 / ε) - ∫ y, truncPairKernel ε f η (y, x)) := by
    ext x
    rw [mul_comm (truncHalfLaplacian1D ε f x) (η x), mul_truncHalfLaplacian1D_eq_pair hf hε η x,
      mul_comm (η x) (f x)]
    simp_rw [← truncPairKernel_swap ε f η x]
  have hrhs : (fun x ↦ f x * truncHalfLaplacian1D ε η x) =
      fun x ↦ Real.pi⁻¹ * (f x * η x * (2 / ε) - ∫ y, truncPairKernel ε f η (x, y)) :=
    funext (mul_truncHalfLaplacian1D_eq_pair (memCauchyTail1D_of_eta_bound hη_meas hη_bound) hε f)
  rw [hlhs, hrhs, integral_const_mul, integral_const_mul,
    integral_sub hdiag hK.integral_prod_right, integral_sub hdiag hK.integral_prod_left,
    integral_integral_swap (f := fun x y ↦ truncPairKernel ε f η (x, y)) hK]

end SecondDiffAndSymmetry

/-! ### 4. Explicit evaluations on the Cauchy–Poisson kernel and its logarithm -/

section KernelAndLogEvaluations

/-- Time derivative of `s ↦ cauchyHeatKernel1D (x - y₀) s` at `t > 0`:
`∂_t k(x - y₀, t) = ((x - y₀)² - t²) / (π (t² + (x - y₀)²)²)`. -/
theorem hasDerivAt_cauchyHeatKernel1D_time {t : ℝ} (ht : 0 < t) (x y₀ : ℝ) :
    HasDerivAt (fun s ↦ cauchyHeatKernel1D (x - y₀) s)
      (((x - y₀) ^ 2 - t ^ 2) / (Real.pi * (t ^ 2 + (x - y₀) ^ 2) ^ 2)) t := by
  have hd_den : HasDerivAt (fun s : ℝ ↦ Real.pi * (s ^ 2 + (x - y₀) ^ 2)) (Real.pi * (2 * t)) t :=
    ((((hasDerivAt_id' t).pow 2).add_const ((x - y₀) ^ 2)).const_mul Real.pi).congr_deriv (by simp)
  have hquot : HasDerivAt (fun s : ℝ ↦ s / (Real.pi * (s ^ 2 + (x - y₀) ^ 2)))
      (((x - y₀) ^ 2 - t ^ 2) / (Real.pi * (t ^ 2 + (x - y₀) ^ 2) ^ 2)) t := by
    refine ((hasDerivAt_id' t).div hd_den (by positivity)).congr_deriv ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq : t ^ 2 + (x - y₀) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, hsq]; ring
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs using cauchyHeatKernel1D_eq_div hs.out.ne' (x - y₀)

/-- Explicit Cauchy principal-value half-Laplacian of the shifted Cauchy–Poisson heat kernel
`y ↦ cauchyHeatKernel1D (y - y₀) t` (`t > 0`) at `x`. -/
theorem hasPVHalfLaplacian1DAt_cauchyHeatKernel1D {t : ℝ} (ht : 0 < t) (x y₀ : ℝ) :
    HasPVHalfLaplacian1DAt (fun y ↦ cauchyHeatKernel1D (y - y₀) t) x
      ((t ^ 2 - (x - y₀) ^ 2) / (Real.pi * (t ^ 2 + (x - y₀) ^ 2) ^ 2)) := by
  let g : ℝ → ℝ := fun y ↦ (1 + y ^ 2)⁻¹
  have hg_cont : Continuous g := Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity
  have hg_tail : MemCauchyTail1D g :=
    MemCauchyTail1D.of_bounded (C := 1) hg_cont.aestronglyMeasurable fun y ↦ by
      dsimp only [g]; rw [abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg y])
  let z : ℝ := (x - y₀) / t
  have hsd_eq : FractionalEvolution.secondDiffKernel1D g z =
      fun h ↦ (g (z + h) + g (z - h) - 2 * g z) / h ^ 2 :=
    funext fun h ↦ FractionalEvolution.secondDiffKernel1D_def g z h
  have hsd_int : IntegrableOn (fun h ↦ (g (z + h) + g (z - h) - 2 * g z) / h ^ 2)
      (Ioi 0) volume :=
    hsd_eq ▸ FractionalEvolution.integrableOn_secondDiffKernel1D_inv_one_add_sq z
  have hpv_g := hasPVHalfLaplacian1DAt_of_integrableOn_secondDiff
    hg_cont.locallyIntegrable hg_tail hsd_int
  have hint_g : ∫ h in Ioi 0, (g (z + h) + g (z - h) - 2 * g z) / h ^ 2 =
      Real.pi * (z ^ 2 - 1) / (1 + z ^ 2) ^ 2 := by
    rw [← hsd_eq, ← FractionalEvolution.halfLaplacian1D_def]
    exact FractionalEvolution.halfLaplacian1D_inv_one_add_sq z
  rw [hint_g] at hpv_g
  have hpv_scaled := ((hpv_g.comp_div_right ht).comp_sub_right).const_mul (Real.pi * t)⁻¹
  have hfun : (fun y ↦ (Real.pi * t)⁻¹ * g ((y - y₀) / t)) =
      fun y ↦ cauchyHeatKernel1D (y - y₀) t := by
    ext y; dsimp only [g]; rw [cauchyHeatKernel1D_eq_inv_sq, div_pow]
  have hval : (Real.pi * t)⁻¹ * (t⁻¹ * (-Real.pi⁻¹ *
      (Real.pi * (z ^ 2 - 1) / (1 + z ^ 2) ^ 2))) =
      (t ^ 2 - (x - y₀) ^ 2) / (Real.pi * (t ^ 2 + (x - y₀) ^ 2) ^ 2) := by
    dsimp only [z]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have ht_ne : t ≠ 0 := ht.ne'
    have hsq : t ^ 2 + (x - y₀) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, ht_ne, hsq]; ring
  rwa [hfun, hval] at hpv_scaled

/-- Fundamental-solution identity for `cauchyHeatKernel1D` (`t > 0`):
`y ↦ cauchyHeatKernel1D (y - y₀) t` admits the principal-value half-Laplacian
`-∂_t (cauchyHeatKernel1D (x - y₀) t)` at every `x : ℝ`. -/
theorem hasPVHalfLaplacian1DAt_cauchyHeatKernel1D_neg_deriv {t : ℝ} (ht : 0 < t) (x y₀ : ℝ) :
    HasPVHalfLaplacian1DAt (fun y ↦ cauchyHeatKernel1D (y - y₀) t) x
      (-deriv (fun s ↦ cauchyHeatKernel1D (x - y₀) s) t) := by
  rw [(hasDerivAt_cauchyHeatKernel1D_time ht x y₀).deriv]
  convert hasPVHalfLaplacian1DAt_cauchyHeatKernel1D ht x y₀ using 1; ring

/-- Value of `pvHalfLaplacian1D` on the shifted Cauchy–Poisson heat kernel (`t > 0`). -/
theorem pvHalfLaplacian1D_cauchyHeatKernel1D {t : ℝ} (ht : 0 < t) (x y₀ : ℝ) :
    pvHalfLaplacian1D (fun y ↦ cauchyHeatKernel1D (y - y₀) t) x =
      (t ^ 2 - (x - y₀) ^ 2) / (Real.pi * (t ^ 2 + (x - y₀) ^ 2) ^ 2) :=
  (hasPVHalfLaplacian1DAt_cauchyHeatKernel1D ht x y₀).pvHalfLaplacian1D_eq

private lemma log_one_add_sq_le_four_rpow (y : ℝ) :
    Real.log (1 + y ^ 2) ≤ 4 * (1 + y ^ 2) ^ (1 / 4 : ℝ) := by
  have hy_pos : 0 < 1 + y ^ 2 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (1 / 4 : ℝ))
  rw [Real.log_rpow hy_pos] at hlog; linarith

/-- Weighted Cauchy tail integrability of `y ↦ log (1 + y²)` on `ℝ`. -/
theorem memCauchyTail1D_log_one_add_sq : MemCauchyTail1D (fun y ↦ Real.log (1 + y ^ 2)) := by
  rw [memCauchyTail1D_iff, ← integrableOn_univ]
  have huniv : Icc (-1 : ℝ) 1 ∪ pvExterior1D 0 1 = (univ : Set ℝ) := by
    ext y; simp only [mem_union, mem_Icc, mem_pvExterior1D, zero_sub, abs_neg, mem_univ, iff_true]
    exact (le_or_gt |y| 1).imp abs_le.mp id
  rw [← huniv, pvExterior1D_eq_union zero_le_one 0, zero_sub, zero_add]
  have hcont : Continuous (fun y : ℝ ↦ Real.log (1 + y ^ 2) / (1 + y ^ 2)) :=
    Continuous.div₀ (Continuous.log (by fun_prop) fun _ ↦ by positivity)
      (by fun_prop) fun _ ↦ by positivity
  have hIoi : IntegrableOn (fun y : ℝ ↦ Real.log (1 + y ^ 2) / (1 + y ^ 2)) (Ioi 1) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul
      4).mono' hcont.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
    have hy_pos : 0 < y := zero_lt_one.trans hy
    have h1y_pos : 0 < 1 + y ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.log_nonneg (by linarith [sq_nonneg y])),
      abs_of_pos h1y_pos]
    calc Real.log (1 + y ^ 2) / (1 + y ^ 2)
        ≤ 4 * (1 + y ^ 2) ^ (1 / 4 : ℝ) / (1 + y ^ 2) :=
          div_le_div_of_nonneg_right (log_one_add_sq_le_four_rpow y) h1y_pos.le
      _ = 4 * ((1 + y ^ 2) ^ (3 / 4 : ℝ))⁻¹ := by
          rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one (1 + y ^ 2),
            ← Real.rpow_add h1y_pos, show (1 / 4 : ℝ) + -1 = -(3 / 4 : ℝ) by norm_num,
            Real.rpow_neg h1y_pos.le]
      _ ≤ 4 * ((y ^ 2) ^ (3 / 4 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left
            (inv_anti₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hy_pos) _)
              (Real.rpow_le_rpow (sq_nonneg y) (by linarith) (by norm_num))) (by positivity)
      _ = 4 * y ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy_pos.le,
            ← Real.rpow_neg hy_pos.le]; norm_num
  have hIio : IntegrableOn (fun y : ℝ ↦ Real.log (1 + y ^ 2) / (1 + y ^ 2)) (Iio (-1)) volume := by
    have hsub := (integrableOn_Ioi_comp_sub
      (fun y : ℝ ↦ Real.log (1 + y ^ 2) / (1 + y ^ 2)) 0 1).mp
    simp only [zero_sub] at hsub
    exact hsub (hIoi.congr_fun (fun y _ ↦ by ring_nf) measurableSet_Ioi)
  exact hcont.continuousOn.integrableOn_Icc.union (hIio.union hIoi)

private def logSecondDiff (x h : ℝ) : ℝ :=
  Real.log (1 + (x + h) ^ 2) + Real.log (1 + (x - h) ^ 2) - 2 * Real.log (1 + x ^ 2)

private def logKernelAntideriv (x h : ℝ) : ℝ :=
  -(logSecondDiff x h / h) +
    (2 / (1 + x ^ 2)) * (Real.arctan (x + h) + Real.arctan (h - x)) -
    (x / (1 + x ^ 2)) * Real.log ((1 + (x + h) ^ 2) / (1 + (x - h) ^ 2))

private lemma hasDerivAt_quad_shifts (x h : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 + (x + s) ^ 2) (2 * (x + h)) h ∧
      HasDerivAt (fun s : ℝ ↦ 1 + (x - s) ^ 2) (-2 * (x - h)) h :=
  ⟨((((hasDerivAt_id' h).const_add x).pow 2).const_add 1).congr_deriv (by simp),
    ((((hasDerivAt_id' h).const_sub x).pow 2).const_add 1).congr_deriv (by simp)⟩

private lemma hasDerivAt_logSecondDiff (x h : ℝ) :
    HasDerivAt (logSecondDiff x)
      (2 * (x + h) / (1 + (x + h) ^ 2) - 2 * (x - h) / (1 + (x - h) ^ 2)) h := by
  unfold logSecondDiff; obtain ⟨h1, h2⟩ := hasDerivAt_quad_shifts x h
  exact (((h1.log (by positivity)).add (h2.log (by positivity))).sub_const
    (2 * Real.log (1 + x ^ 2))).congr_deriv (by ring)

private lemma hasDerivAt_logKernelAntideriv {x h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (logKernelAntideriv x) (logSecondDiff x h / h ^ 2) h := by
  unfold logKernelAntideriv
  have hquot := ((hasDerivAt_logSecondDiff x h).div (hasDerivAt_id' h) hh).neg
  have ha1 : HasDerivAt (fun s : ℝ ↦ Real.arctan (x + s)) (1 / (1 + (x + h) ^ 2)) h :=
    (((hasDerivAt_id' h).const_add x).arctan).congr_deriv (by ring)
  have ha2 : HasDerivAt (fun s : ℝ ↦ Real.arctan (s - x)) (1 / (1 + (x - h) ^ 2)) h :=
    (((hasDerivAt_id' h).sub_const x).arctan).congr_deriv
      (by rw [show (h - x) ^ 2 = (x - h) ^ 2 by ring]; ring)
  obtain ⟨hq1, hq2⟩ := hasDerivAt_quad_shifts x h
  have hlog_ratio : HasDerivAt (fun s : ℝ ↦ Real.log ((1 + (x + s) ^ 2) / (1 + (x - s) ^ 2)))
      (2 * (x + h) / (1 + (x + h) ^ 2) + 2 * (x - h) / (1 + (x - h) ^ 2)) h := by
    rw [show (fun s : ℝ ↦ Real.log ((1 + (x + s) ^ 2) / (1 + (x - s) ^ 2))) =
      fun s ↦ Real.log (1 + (x + s) ^ 2) - Real.log (1 + (x - s) ^ 2) from
      funext fun _ ↦ Real.log_div (by positivity) (by positivity)]
    exact ((hq1.log (by positivity)).sub (hq2.log (by positivity))).congr_deriv (by ring)
  refine ((hquot.add ((ha1.add ha2).const_mul (2 / (1 + x ^ 2)))).sub
    (hlog_ratio.const_mul (x / (1 + x ^ 2)))).congr_deriv ?_
  have hd1 : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  have hd2 : (1 + (x + h) ^ 2 : ℝ) ≠ 0 := by positivity
  have hd3 : (1 + (x - h) ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hh, hd1, hd2, hd3]; ring

private lemma continuousAt_logKernelAntideriv_zero (x : ℝ) :
    ContinuousAt (logKernelAntideriv x) 0 := by
  unfold logKernelAntideriv
  have hd0 : HasDerivAt (logSecondDiff x) 0 0 := by simpa using hasDerivAt_logSecondDiff x 0
  have h0 : logSecondDiff x 0 = 0 := by unfold logSecondDiff; simp; ring
  have hslope : ContinuousAt (fun h : ℝ ↦ logSecondDiff x h / h) 0 := by
    rw [continuousAt_iff_punctured_nhds]
    have hsl := hd0.tendsto_slope_zero
    simp only [h0, sub_zero, zero_add] at hsl; simpa [div_eq_inv_mul] using hsl
  have harc_cont : Continuous (fun h : ℝ ↦ Real.arctan (x + h) + Real.arctan (h - x)) :=
    (Real.continuous_arctan.comp (by fun_prop)).add (Real.continuous_arctan.comp (by fun_prop))
  have hlog_cont : Continuous (fun h : ℝ ↦ Real.log ((1 + (x + h) ^ 2) / (1 + (x - h) ^ 2))) :=
    Continuous.log (Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity)
      fun _ ↦ by positivity
  exact (hslope.neg.add (continuous_const.mul harc_cont).continuousAt).sub
    (continuous_const.mul hlog_cont).continuousAt

private lemma tendsto_log_div_atTop : Tendsto (fun h : ℝ ↦ Real.log h / h) atTop (𝓝 0) := by
  have hupper : Tendsto (fun h : ℝ ↦ 2 * (h ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).inv_tendsto_atTop.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
    exact div_nonneg (Real.log_nonneg hh) (zero_lt_one.trans_le hh).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
    have hh_pos : 0 < h := zero_lt_one.trans_le hh
    have hr := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hh_pos (1 / 2 : ℝ))
    rw [Real.log_rpow hh_pos] at hr
    calc Real.log h / h
        ≤ 2 * h ^ (1 / 2 : ℝ) / h := div_le_div_of_nonneg_right (by linarith) hh_pos.le
      _ = 2 * (h ^ (1 / 2 : ℝ))⁻¹ := by
          rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one h, ← Real.rpow_add hh_pos,
            show (1 / 2 : ℝ) + -1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hh_pos.le]

private lemma tendsto_logKernelAntideriv_atTop (x : ℝ) :
    Tendsto (logKernelAntideriv x) atTop (𝓝 (2 * Real.pi / (1 + x ^ 2))) := by
  unfold logKernelAntideriv
  have hq_plus : Tendsto (fun h : ℝ ↦ h⁻¹ ^ 2 + (x * h⁻¹ + 1) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).add
      (((tendsto_inv_atTop_zero.const_mul x).add_const 1).pow 2)
  have hq_minus : Tendsto (fun h : ℝ ↦ h⁻¹ ^ 2 + (x * h⁻¹ - 1) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).add
      (((tendsto_inv_atTop_zero.const_mul x).sub_const 1).pow 2)
  have hl_plus : Tendsto (fun h : ℝ ↦ Real.log (h⁻¹ ^ 2 + (x * h⁻¹ + 1) ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hq_plus
  have hl_minus : Tendsto (fun h : ℝ ↦ Real.log (h⁻¹ ^ 2 + (x * h⁻¹ - 1) ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hq_minus
  have hterm1 : Tendsto (fun h : ℝ ↦ -(logSecondDiff x h / h)) atTop (𝓝 0) := by
    have hconst_div := ((hl_plus.add hl_minus).sub_const (2 * Real.log (1 + x ^ 2))).div_atTop
      tendsto_id
    have hsum : Tendsto (fun h : ℝ ↦ -(4 * (Real.log h / h) +
        (Real.log (h⁻¹ ^ 2 + (x * h⁻¹ + 1) ^ 2) +
          Real.log (h⁻¹ ^ 2 + (x * h⁻¹ - 1) ^ 2) - 2 * Real.log (1 + x ^ 2)) / h))
        atTop (𝓝 0) := by simpa using ((tendsto_log_div_atTop.const_mul 4).add hconst_div).neg
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    dsimp only [logSecondDiff]
    have hp_eq : 1 + (x + h) ^ 2 = h ^ 2 * (h⁻¹ ^ 2 + (x * h⁻¹ + 1) ^ 2) := by field_simp [hh.ne']
    have hm_eq : 1 + (x - h) ^ 2 = h ^ 2 * (h⁻¹ ^ 2 + (x * h⁻¹ - 1) ^ 2) := by field_simp [hh.ne']
    rw [hp_eq, hm_eq, Real.log_mul (pow_ne_zero 2 hh.ne') (by positivity),
      Real.log_mul (pow_ne_zero 2 hh.ne') (by positivity), Real.log_pow, Nat.cast_ofNat]; ring
  have harc_top : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have harc_sum : Tendsto (fun h : ℝ ↦ Real.arctan (x + h) + Real.arctan (h - x))
      atTop (𝓝 Real.pi) := by
    have hplus : Tendsto (fun h : ℝ ↦ Real.arctan (x + h)) atTop (𝓝 (Real.pi / 2)) :=
      harc_top.comp (tendsto_atTop_add_const_left atTop x tendsto_id)
    have hminus : Tendsto (fun h : ℝ ↦ Real.arctan (h - x)) atTop (𝓝 (Real.pi / 2)) := by
      rw [show (fun h : ℝ ↦ Real.arctan (h - x)) = fun h ↦ Real.arctan (h + -x) from
        funext fun _ ↦ by ring_nf]
      exact harc_top.comp (tendsto_atTop_add_const_right atTop (-x) tendsto_id)
    simpa only [add_halves] using hplus.add hminus
  have hlog_rat : Tendsto (fun h : ℝ ↦ Real.log ((1 + (x + h) ^ 2) / (1 + (x - h) ^ 2)))
      atTop (𝓝 0) := by
    have hrat_lim : Tendsto
        (fun h : ℝ ↦ (h⁻¹ ^ 2 + (x * h⁻¹ + 1) ^ 2) / (h⁻¹ ^ 2 + (x * h⁻¹ - 1) ^ 2))
        atTop (𝓝 (1 / 1)) := hq_plus.div hq_minus one_ne_zero
    rw [div_one] at hrat_lim
    have hrat : Tendsto (fun h : ℝ ↦ (1 + (x + h) ^ 2) / (1 + (x - h) ^ 2)) atTop (𝓝 1) := by
      refine hrat_lim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
      have hd1 : (1 + (x - h) ^ 2 : ℝ) ≠ 0 := by positivity
      have hd2 : h⁻¹ ^ 2 + (x * h⁻¹ - 1) ^ 2 ≠ 0 := by positivity
      field_simp [hh.ne', hd1, hd2]
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
  convert (hterm1.add (harc_sum.const_mul (2 / (1 + x ^ 2)))).sub
    (hlog_rat.const_mul (x / (1 + x ^ 2))) using 2
  ring

/-- Exact evaluation of the symmetric second-difference integral of `y ↦ log (1 + y²)` on `(0, ∞)`:
`∫ h in Ioi 0, (log (1 + (x + h)²) + log (1 + (x - h)²) - 2 * log (1 + x²)) / h² = 2π / (1 + x²)`.
-/
theorem integral_Ioi_secondDiff_log_one_add_sq (x : ℝ) :
    ∫ h in Ioi 0,
      (Real.log (1 + (x + h) ^ 2) + Real.log (1 + (x - h) ^ 2) -
        2 * Real.log (1 + x ^ 2)) / h ^ 2 =
      2 * Real.pi / (1 + x ^ 2) := by
  have hcd : ContDiff ℝ 2 (fun y : ℝ ↦ Real.log (1 + y ^ 2)) :=
    ContDiff.log (by fun_prop) fun _ ↦ by positivity
  have hint := ContDiff.integrableOn_secondDiff_of_memCauchyTail1D hcd
    memCauchyTail1D_log_one_add_sq x
  have h0 : logKernelAntideriv x 0 = 0 := by
    unfold logKernelAntideriv logSecondDiff; simp [Real.arctan_neg]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (continuousAt_logKernelAntideriv_zero x).continuousWithinAt
    (fun _ hh ↦ hasDerivAt_logKernelAntideriv hh.out.ne') hint
    (tendsto_logKernelAntideriv_atTop x)
  rwa [h0, sub_zero] at hftc

/-- Explicit Cauchy principal-value half-Laplacian of `y ↦ log (cauchyHeatKernel1D (y - y₀) t)`
(`t > 0`) at `x`. -/
theorem hasPVHalfLaplacian1DAt_log_cauchyHeatKernel1D {t : ℝ} (ht : 0 < t) (x y₀ : ℝ) :
    HasPVHalfLaplacian1DAt (fun y ↦ Real.log (cauchyHeatKernel1D (y - y₀) t)) x
      (2 * t / (t ^ 2 + (x - y₀) ^ 2)) := by
  let g : ℝ → ℝ := fun y ↦ Real.log (1 + y ^ 2)
  have hg_cd : ContDiff ℝ 2 g := ContDiff.log (by fun_prop) fun _ ↦ by positivity
  let z : ℝ := (x - y₀) / t
  have hpv_g := hasPVHalfLaplacian1DAt_of_integrableOn_secondDiff
    hg_cd.continuous.locallyIntegrable memCauchyTail1D_log_one_add_sq
    (ContDiff.integrableOn_secondDiff_of_memCauchyTail1D hg_cd memCauchyTail1D_log_one_add_sq z)
  rw [integral_Ioi_secondDiff_log_one_add_sq z] at hpv_g
  have hpv_scaled := (((hpv_g.comp_div_right ht).comp_sub_right).neg).add_const
    (Real.log (Real.pi * t)⁻¹)
  have hfun : (fun y ↦ -g ((y - y₀) / t) + Real.log (Real.pi * t)⁻¹) =
      fun y ↦ Real.log (cauchyHeatKernel1D (y - y₀) t) := by
    ext y; dsimp only [g]
    rw [cauchyHeatKernel1D_eq_inv_sq, div_pow, Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_inv]; ring
  have hval : -(t⁻¹ * (-Real.pi⁻¹ * (2 * Real.pi / (1 + z ^ 2)))) =
      2 * t / (t ^ 2 + (x - y₀) ^ 2) := by
    dsimp only [z]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have ht_ne : t ≠ 0 := ht.ne'
    have hsq : t ^ 2 + (x - y₀) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, ht_ne, hsq]
  rwa [hfun, hval] at hpv_scaled

/-- Value of `pvHalfLaplacian1D` on `y ↦ log (cauchyHeatKernel1D (y - y₀) t)` (`t > 0`). -/
theorem pvHalfLaplacian1D_log_cauchyHeatKernel1D {t : ℝ} (ht : 0 < t) (x y₀ : ℝ) :
    pvHalfLaplacian1D (fun y ↦ Real.log (cauchyHeatKernel1D (y - y₀) t)) x =
      2 * t / (t ^ 2 + (x - y₀) ^ 2) :=
  (hasPVHalfLaplacian1DAt_log_cauchyHeatKernel1D ht x y₀).pvHalfLaplacian1D_eq

/-- Sharp lower bound `-(-Δ)_{PV}^{1/2} (log k(· - y₀, t))(x) ≥ -2 / t` for `t > 0`. -/
theorem neg_pvHalfLaplacian1D_log_cauchyHeatKernel1D_ge {t : ℝ} (ht : 0 < t) (x y₀ : ℝ) :
    -pvHalfLaplacian1D (fun y ↦ Real.log (cauchyHeatKernel1D (y - y₀) t)) x ≥ -2 / t := by
  rw [pvHalfLaplacian1D_log_cauchyHeatKernel1D ht x y₀]
  have ht_ne : t ≠ 0 := ht.ne'
  have hsq : t ^ 2 + (x - y₀) ^ 2 ≠ 0 := by positivity
  have hdiff : -(2 * t / (t ^ 2 + (x - y₀) ^ 2)) - (-2 / t) =
      2 * (x - y₀) ^ 2 / (t * (t ^ 2 + (x - y₀) ^ 2)) := by field_simp [ht_ne, hsq]; ring
  linarith [show 0 ≤ 2 * (x - y₀) ^ 2 / (t * (t ^ 2 + (x - y₀) ^ 2)) by positivity]

/-- Equality `-(-Δ)_{PV}^{1/2} (log k(· - y₀, t))(x) = -2 / t` (`t > 0`) holds if and only if
`x = y₀`. -/
theorem neg_pvHalfLaplacian1D_log_cauchyHeatKernel1D_eq_iff {t : ℝ} (ht : 0 < t) (x y₀ : ℝ) :
    -pvHalfLaplacian1D (fun y ↦ Real.log (cauchyHeatKernel1D (y - y₀) t)) x = -2 / t ↔
      x = y₀ := by
  rw [pvHalfLaplacian1D_log_cauchyHeatKernel1D ht x y₀]
  have ht_ne : t ≠ 0 := ht.ne'
  have hsq : t ^ 2 + (x - y₀) ^ 2 ≠ 0 := by positivity
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hsub : -(2 * t / (t ^ 2 + (x - y₀) ^ 2)) - (-2 / t) = 0 := sub_eq_zero.mpr heq
    rw [show -(2 * t / (t ^ 2 + (x - y₀) ^ 2)) - (-2 / t) =
      2 * (x - y₀) ^ 2 / (t * (t ^ 2 + (x - y₀) ^ 2)) by field_simp [ht_ne, hsq]; ring,
      div_eq_zero_iff] at hsub
    exact hsub.elim (fun hnum ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
      (fun hden ↦ absurd hden (mul_ne_zero ht_ne hsq))
  · rintro rfl; field_simp [ht_ne]; ring

end KernelAndLogEvaluations

end PaperLib.PDE

end

end
