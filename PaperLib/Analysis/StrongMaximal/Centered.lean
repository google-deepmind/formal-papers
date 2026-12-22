module

public import PaperLib.Analysis.StrongMaximal.DyadicGrid

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Centered Strong Maximal Operator on `ℝ^d`

This module defines the centered strong maximal operator `MeasureTheory.centeredStrongMaximal`
on `Fin d → ℝ` (`ℝ^d`) and establishes its canonical API:

1. **Definition and box averages**: `centeredStrongMaximal` takes the supremum of integral
   averages of `‖f‖ₑ` over centered open coordinate boxes `∏ᵢ (xᵢ - rᵢ, xᵢ + rᵢ)` with
   `rᵢ > 0`, and coincides with the supremum over centered closed boxes `∏ᵢ [xᵢ - rᵢ, xᵢ + rᵢ]`.
2. **Lower semicontinuity and Borel measurability**: `lowerSemicontinuous_centeredStrongMaximal`
   and unconditional Borel measurability `measurable_centeredStrongMaximal` for every `f`.
3. **Order, `L^∞`, scaling, and sublinearity properties**: almost-everywhere monotonicity and
   congruence, `L^∞` non-expansiveness, evaluation on constants, homogeneity, and subadditivity.
4. **Comparison with `strongMaximal` and unit-box benchmark**: pointwise equivalence
   `centeredStrongMaximal f x ≤ strongMaximal f x ≤ 2 ^ d * centeredStrongMaximal f x` and
   exact evaluation on `1_{(-1, 1)^d}` at the origin.

## Main declarations

* `MeasureTheory.centeredStrongMaximal`, `MeasureTheory.centeredStrongMaximal_def`.
* `MeasureTheory.setLAverage_centeredOpenBox_le_centeredStrongMaximal`,
  `MeasureTheory.setLAverage_centeredClosedBox_eq_openBox`,
  `MeasureTheory.setLAverage_centeredClosedBox_le_centeredStrongMaximal`,
  `MeasureTheory.centeredStrongMaximal_eq_iSup_closedBox`.
* `MeasureTheory.centeredStrongMaximal_le`, `MeasureTheory.lt_centeredStrongMaximal_iff`.
* `MeasureTheory.lowerSemicontinuous_centeredStrongMaximal`,
  `MeasureTheory.measurable_centeredStrongMaximal`.
* `MeasureTheory.centeredStrongMaximal_mono_ae`, `MeasureTheory.centeredStrongMaximal_congr_ae`,
  `MeasureTheory.centeredStrongMaximal_enorm`,
  `MeasureTheory.centeredStrongMaximal_le_eLpNormEssSup`,
  `MeasureTheory.centeredStrongMaximal_le_of_forall_le`,
  `MeasureTheory.centeredStrongMaximal_const`,
  `MeasureTheory.centeredStrongMaximal_const_smul_of_enorm_ne_top`,
  `MeasureTheory.centeredStrongMaximal_const_smul`,
  `MeasureTheory.centeredStrongMaximal_zero`, `MeasureTheory.centeredStrongMaximal_add_le`.
* `MeasureTheory.centeredStrongMaximal_le_strongMaximal`,
  `MeasureTheory.strongMaximal_le_two_pow_mul_centeredStrongMaximal`,
  `MeasureTheory.centeredStrongMaximal_indicator_unitBox_const`,
  `MeasureTheory.centeredStrongMaximal_indicator_unitBox_one`.

## References

* Moyan Qin, Huoxiong Wu, Qingying Xue, *The limiting weak type behaviors and The lower bound
  for a new weak $L\log L$ type norm of strong maximal operators*, arXiv:2104.03497 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open Filter Metric Set
open scoped ENNReal NNReal Topology

section CenteredMaximal

variable {d : ℕ} {F F' : Type*} [ENorm F] [ENorm F']

/-- The centered strong maximal operator on `ℝ^d` (`Fin d → ℝ`), taking the supremum of
integral averages of `‖f‖ₑ` over centered open coordinate boxes `∏ᵢ (xᵢ - rᵢ, xᵢ + rᵢ)` with
positive radii `rᵢ > 0`. -/
noncomputable def centeredStrongMaximal (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ (r : Fin d → ℝ) (_ : ∀ i, 0 < r i),
    ⨍⁻ y in Set.univ.pi (fun i ↦ Ioo (x i - r i) (x i + r i)), ‖f y‖ₑ ∂volume

/-- Unfolding formula for `MeasureTheory.centeredStrongMaximal`. -/
theorem centeredStrongMaximal_def (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    centeredStrongMaximal f x =
      ⨆ (r : Fin d → ℝ) (_ : ∀ i, 0 < r i),
        ⨍⁻ y in Set.univ.pi (fun i ↦ Ioo (x i - r i) (x i + r i)), ‖f y‖ₑ ∂volume := by
  rfl

private lemma centeredOpenBox_isAxisParallelRect (x : Fin d → ℝ) {r : Fin d → ℝ}
    (hr : ∀ i, 0 < r i) :
    IsAxisParallelRect d (Set.univ.pi fun i ↦ Ioo (x i - r i) (x i + r i)) :=
  isAxisParallelRect_pi_Ioo fun i ↦ by linarith [hr i]

private lemma centeredOpenBox_ae_eq_closedBox (x : Fin d → ℝ) {r : Fin d → ℝ}
    (hr : ∀ i, 0 < r i) :
    (Set.univ.pi fun i ↦ Ioo (x i - r i) (x i + r i)) =ᵐ[volume]
      Set.univ.pi fun i ↦ Icc (x i - r i) (x i + r i) := by
  set U : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Ioo (x i - r i) (x i + r i)
  set C : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Icc (x i - r i) (x i + r i)
  have hsub : U ⊆ C := Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self
  have hC : IsAxisParallelRect d C := isAxisParallelRect_pi_Icc fun i ↦ by linarith [hr i]
  have hvol : volume C ≤ volume U := by
    rw [volume_pi_pi, volume_pi_pi]
    exact le_of_eq (Finset.prod_congr rfl fun i _ ↦ by rw [Real.volume_Icc, Real.volume_Ioo])
  exact ae_eq_of_subset_of_measure_ge hsub hvol
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet hC.volume_ne_top

/-- The average of `‖f‖ₑ` over any centered open box `∏ᵢ (xᵢ - rᵢ, xᵢ + rᵢ)` (`rᵢ > 0`) is
bounded by `centeredStrongMaximal f x`. -/
theorem setLAverage_centeredOpenBox_le_centeredStrongMaximal (f : (Fin d → ℝ) → F)
    {x r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    ⨍⁻ y in Set.univ.pi (fun i ↦ Ioo (x i - r i) (x i + r i)), ‖f y‖ₑ ∂volume ≤
      centeredStrongMaximal f x := by
  rw [centeredStrongMaximal_def]
  exact le_iSup₂_of_le r hr le_rfl

/-- On any centered box with positive radii `rᵢ > 0`, the average of `‖f‖ₑ` over the closed box
`∏ᵢ [xᵢ - rᵢ, xᵢ + rᵢ]` equals the average over the open box `∏ᵢ (xᵢ - rᵢ, xᵢ + rᵢ)`. -/
theorem setLAverage_centeredClosedBox_eq_openBox (f : (Fin d → ℝ) → F) {x r : Fin d → ℝ}
    (hr : ∀ i, 0 < r i) :
    ⨍⁻ y in Set.univ.pi (fun i ↦ Icc (x i - r i) (x i + r i)), ‖f y‖ₑ ∂volume =
      ⨍⁻ y in Set.univ.pi (fun i ↦ Ioo (x i - r i) (x i + r i)), ‖f y‖ₑ ∂volume :=
  setLAverage_congr (centeredOpenBox_ae_eq_closedBox x hr).symm

/-- The average of `‖f‖ₑ` over any centered closed box `∏ᵢ [xᵢ - rᵢ, xᵢ + rᵢ]` (`rᵢ > 0`) is
bounded by `centeredStrongMaximal f x`. -/
theorem setLAverage_centeredClosedBox_le_centeredStrongMaximal (f : (Fin d → ℝ) → F)
    {x r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    ⨍⁻ y in Set.univ.pi (fun i ↦ Icc (x i - r i) (x i + r i)), ‖f y‖ₑ ∂volume ≤
      centeredStrongMaximal f x := by
  rw [setLAverage_centeredClosedBox_eq_openBox f hr]
  exact setLAverage_centeredOpenBox_le_centeredStrongMaximal f hr

/-- Equivalence of centered open-box and closed-box suprema for `centeredStrongMaximal`. -/
theorem centeredStrongMaximal_eq_iSup_closedBox (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    centeredStrongMaximal f x =
      ⨆ (r : Fin d → ℝ) (_ : ∀ i, 0 < r i),
        ⨍⁻ y in Set.univ.pi (fun i ↦ Icc (x i - r i) (x i + r i)), ‖f y‖ₑ ∂volume := by
  rw [centeredStrongMaximal_def]
  exact iSup_congr fun _ ↦ iSup_congr fun hr ↦
    (setLAverage_centeredClosedBox_eq_openBox f hr).symm

/-- Elimination rule for `centeredStrongMaximal`. -/
theorem centeredStrongMaximal_le {f : (Fin d → ℝ) → F} {x : Fin d → ℝ} {a : ℝ≥0∞}
    (h : ∀ r : Fin d → ℝ, (∀ i, 0 < r i) →
      ⨍⁻ y in Set.univ.pi (fun i ↦ Ioo (x i - r i) (x i + r i)), ‖f y‖ₑ ∂volume ≤ a) :
    centeredStrongMaximal f x ≤ a := by
  rw [centeredStrongMaximal_def]
  exact iSup₂_le h

/-- Strict lower-bound characterization for `centeredStrongMaximal`. -/
theorem lt_centeredStrongMaximal_iff {f : (Fin d → ℝ) → F} {x : Fin d → ℝ} {t : ℝ≥0∞} :
    t < centeredStrongMaximal f x ↔
      ∃ r : Fin d → ℝ, (∀ i, 0 < r i) ∧
        t < ⨍⁻ y in Set.univ.pi (fun i ↦ Ioo (x i - r i) (x i + r i)), ‖f y‖ₑ ∂volume := by
  simp only [centeredStrongMaximal_def, lt_iSup_iff, exists_prop]

/-- The centered strong maximal function `centeredStrongMaximal f` is lower semicontinuous on
`ℝ^d` for every function `f` (with no measurability hypothesis on `f`). -/
theorem lowerSemicontinuous_centeredStrongMaximal (f : (Fin d → ℝ) → F) :
    LowerSemicontinuous (centeredStrongMaximal f) := by
  intro x t ht
  have ht_top : t ≠ ∞ := ne_top_of_lt ht
  obtain ⟨r, hr, hlt⟩ := lt_centeredStrongMaximal_iff.mp ht
  set B₀ : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Ioo (x i - r i) (x i + r i)
  have hvol₀ : volume B₀ = ∏ i : Fin d, ENNReal.ofReal (2 * r i) := by
    rw [Real.volume_pi_Ioo]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  rw [setLAverage_eq, hvol₀] at hlt
  have hmul : t * ∏ i : Fin d, ENNReal.ofReal (2 * r i) < ∫⁻ y in B₀, ‖f y‖ₑ ∂volume :=
    ENNReal.mul_lt_of_lt_div hlt
  set V : ℝ → ℝ≥0∞ := fun δ ↦ ENNReal.ofReal (∏ i : Fin d, (2 * r i + 2 * δ))
  have hV0 : V 0 = ∏ i : Fin d, ENNReal.ofReal (2 * r i) := by
    simp only [V, mul_zero, add_zero]
    exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by linarith [hr i]
  have hVcont : Continuous V := ENNReal.continuous_ofReal.comp (by fun_prop)
  have htend : Tendsto (fun δ ↦ t * V δ) (𝓝 0) (𝓝 (t * V 0)) :=
    ENNReal.Tendsto.const_mul (hVcont.tendsto 0) (.inr ht_top)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (htend.eventually (isOpen_Iio.mem_nhds (hV0.symm ▸ hmul)))
  set δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε
  have hδ_lt : t * V δ < ∫⁻ y in B₀, ‖f y‖ₑ ∂volume :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hε)
  have hopen : IsOpen (Set.univ.pi fun i ↦ Ioo (x i - δ) (x i + δ)) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hxN : x ∈ Set.univ.pi fun i ↦ Ioo (x i - δ) (x i + δ) :=
    fun i _ ↦ ⟨by linarith, by linarith⟩
  filter_upwards [hopen.mem_nhds hxN] with z hz
  set r' : Fin d → ℝ := fun i ↦ r i + δ
  have hr' : ∀ i, 0 < r' i := fun i ↦ by linarith [hr i]
  set Bz : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Ioo (z i - r' i) (z i + r' i)
  have hsub : B₀ ⊆ Bz := Set.pi_mono fun i _ y hy ↦ by
    have hzi := hz i trivial
    exact ⟨by linarith [hzi.2, hy.1], by linarith [hzi.1, hy.2]⟩
  have hvolz : volume Bz = V δ := by
    rw [Real.volume_pi_Ioo]
    simp only [V, r']
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by linarith [hr i]]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  have hBz_rect : IsAxisParallelRect d Bz := centeredOpenBox_isAxisParallelRect z hr'
  have hltz : t < ⨍⁻ y in Bz, ‖f y‖ₑ ∂volume := by
    rw [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (.inl hBz_rect.volume_pos.ne')
      (.inl hBz_rect.volume_ne_top), hvolz]
    exact hδ_lt.trans_le (lintegral_mono_set hsub)
  exact hltz.trans_le (setLAverage_centeredOpenBox_le_centeredStrongMaximal f hr')

/-- The centered strong maximal function `centeredStrongMaximal f` is Borel measurable for every
function `f` (with no measurability hypothesis on `f`). -/
@[fun_prop]
theorem measurable_centeredStrongMaximal (f : (Fin d → ℝ) → F) :
    Measurable (centeredStrongMaximal f) :=
  (lowerSemicontinuous_centeredStrongMaximal f).measurable

/-- Pointwise monotonicity of `centeredStrongMaximal` from an a.e. norm inequality. -/
theorem centeredStrongMaximal_mono_ae {f : (Fin d → ℝ) → F} {g : (Fin d → ℝ) → F'}
    (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : Fin d → ℝ) :
    centeredStrongMaximal f x ≤ centeredStrongMaximal g x :=
  centeredStrongMaximal_le fun _ hr ↦
    (setLAverage_mono_ae _ h).trans (setLAverage_centeredOpenBox_le_centeredStrongMaximal g hr)

/-- Almost-everywhere norm congruence invariance for `centeredStrongMaximal`. -/
theorem centeredStrongMaximal_congr_ae {f : (Fin d → ℝ) → F} {g : (Fin d → ℝ) → F'}
    (h : (fun y ↦ ‖f y‖ₑ) =ᵐ[volume] fun y ↦ ‖g y‖ₑ) :
    centeredStrongMaximal f = centeredStrongMaximal g :=
  funext fun x ↦ le_antisymm (centeredStrongMaximal_mono_ae (h.mono fun _ hy ↦ hy.le) x)
    (centeredStrongMaximal_mono_ae (h.mono fun _ hy ↦ hy.ge) x)

@[simp]
theorem centeredStrongMaximal_enorm (f : (Fin d → ℝ) → F) :
    centeredStrongMaximal (fun y ↦ ‖f y‖ₑ) = centeredStrongMaximal f :=
  centeredStrongMaximal_congr_ae (.of_forall fun _ ↦ by simp)

/-- `centeredStrongMaximal f` is bounded pointwise by the `L^∞` essential supremum of `f`. -/
theorem centeredStrongMaximal_le_eLpNormEssSup (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    centeredStrongMaximal f x ≤ eLpNormEssSup f volume := by
  rw [eLpNormEssSup_eq_essSup_eNorm]
  exact centeredStrongMaximal_le fun _ _ ↦ setLAverage_le_essSup _ _

/-- Pointwise `L^∞` non-expansiveness for `centeredStrongMaximal`. -/
theorem centeredStrongMaximal_le_of_forall_le {f : (Fin d → ℝ) → F} {b : ℝ≥0∞}
    (h : ∀ y, ‖f y‖ₑ ≤ b) (x : Fin d → ℝ) : centeredStrongMaximal f x ≤ b :=
  (centeredStrongMaximal_le_eLpNormEssSup f x).trans
    (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall h))

@[simp]
theorem centeredStrongMaximal_const (c : F) (x : Fin d → ℝ) :
    centeredStrongMaximal (fun _ : Fin d → ℝ ↦ c) x = ‖c‖ₑ := by
  refine le_antisymm (centeredStrongMaximal_le_of_forall_le (fun _ ↦ le_rfl) x) ?_
  have hr : ∀ _ : Fin d, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hrect := centeredOpenBox_isAxisParallelRect x hr
  have havg :
      ⨍⁻ _ in Set.univ.pi (fun i ↦ Ioo (x i - 1) (x i + 1)), ‖c‖ₑ ∂volume = ‖c‖ₑ :=
    setLAverage_const hrect.volume_pos.ne' hrect.volume_ne_top ‖c‖ₑ
  exact havg.ge.trans (setLAverage_centeredOpenBox_le_centeredStrongMaximal (fun _ ↦ c) hr)

/-- Positive homogeneity of `centeredStrongMaximal` for a scalar of finite extended norm. -/
theorem centeredStrongMaximal_const_smul_of_enorm_ne_top {𝕜 : Type*} [ENorm 𝕜] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] {c : 𝕜} (hc : ‖c‖ₑ ≠ ∞) (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    centeredStrongMaximal (c • f) x = ‖c‖ₑ * centeredStrongMaximal f x := by
  rw [centeredStrongMaximal_def, centeredStrongMaximal_def, ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  simp only [Pi.smul_apply, eNorm_smul, setLAverage_eq,
    lintegral_const_mul' _ _ hc, mul_div_assoc]

/-- Positive homogeneity of `centeredStrongMaximal` under scalar multiplication. -/
theorem centeredStrongMaximal_const_smul {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] (c : 𝕜) (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    centeredStrongMaximal (c • f) x = ‖c‖ₑ * centeredStrongMaximal f x :=
  centeredStrongMaximal_const_smul_of_enorm_ne_top eNorm_ne_top f x

/-- Pointwise domination of `centeredStrongMaximal` by `strongMaximal`. -/
theorem centeredStrongMaximal_le_strongMaximal (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    centeredStrongMaximal f x ≤ strongMaximal f x :=
  centeredStrongMaximal_le fun _ hr ↦
    setLAverage_le_strongMaximal f (centeredOpenBox_isAxisParallelRect x hr)
      fun i _ ↦ ⟨by linarith [hr i], by linarith [hr i]⟩

/-- Reverse pointwise domination of `strongMaximal` by `2 ^ d * centeredStrongMaximal`. -/
theorem strongMaximal_le_two_pow_mul_centeredStrongMaximal (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    strongMaximal f x ≤ (2 : ℝ≥0∞) ^ d * centeredStrongMaximal f x := by
  refine strongMaximal_le fun R hR hxR ↦ ?_
  obtain ⟨I, a, b, hab, rfl⟩ := isAxisParallelRect_iff_Ioo_Icc.mp hR
  set r : Fin d → ℝ := fun i ↦ max (x i - a i) (b i - x i)
  have hr : ∀ i, 0 < r i := fun i ↦ by
    rcases le_or_gt (x i - a i) (b i - x i) with h | h
    · have hxa : x i - a i ≤ r i := le_max_left _ _
      have hbx : b i - x i ≤ r i := le_max_right _ _
      linarith [(hab i).1]
    · exact lt_max_iff.mpr (.inl (by
        have hxi := (hab i).2.2 (hxR i trivial)
        linarith [(hab i).1, hxi.1, hxi.2]))
  set U : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Ioo (a i) (b i)
  set B : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Ioo (x i - r i) (x i + r i)
  have hUI_ae : U =ᵐ[volume] Set.univ.pi I := by
    have hsub : U ⊆ Set.univ.pi I := Set.pi_mono fun i _ ↦ (hab i).2.1
    have hvol : volume (Set.univ.pi I) ≤ volume U := by
      rw [volume_pi_pi, Real.volume_pi_Ioo]
      exact le_of_eq (Finset.prod_congr rfl fun i _ ↦
        le_antisymm ((measure_mono (hab i).2.2).trans_eq Real.volume_Icc)
          (Real.volume_Ioo.symm.trans_le (measure_mono (hab i).2.1)))
    exact ae_eq_of_subset_of_measure_ge hsub hvol
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet hR.volume_ne_top
  have hUB : U ⊆ B := Set.pi_mono fun i _ _ hy ↦ by
    have hlo : x i - a i ≤ r i := le_max_left _ _
    have hhi : b i - x i ≤ r i := le_max_right _ _
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hvolU : volume U = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := Real.volume_pi_Ioo
  have hvolB : volume B ≤ (2 : ℝ≥0∞) ^ d * volume U := by
    rw [Real.volume_pi_Ioo, hvolU]
    calc ∏ i : Fin d, ENNReal.ofReal ((x i + r i) - (x i - r i))
        = ∏ i : Fin d, ENNReal.ofReal (2 * r i) :=
          Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
      _ ≤ ∏ i : Fin d, ENNReal.ofReal (2 * (b i - a i)) := by
          gcongr with i
          have hxi := (hab i).2.2 (hxR i trivial)
          have h1 : x i - a i ≤ b i - a i := by linarith [hxi.2]
          have h2 : b i - x i ≤ b i - a i := by linarith [hxi.1]
          linarith [max_le h1 h2]
      _ = ∏ i : Fin d, ((2 : ℝ≥0∞) * ENNReal.ofReal (b i - a i)) :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ = (2 : ℝ≥0∞) ^ d * ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hU_rect : IsAxisParallelRect d U := isAxisParallelRect_pi_Ioo fun i ↦ (hab i).1
  have hB_rect : IsAxisParallelRect d B := centeredOpenBox_isAxisParallelRect x hr
  have havg : ⨍⁻ y in U, ‖f y‖ₑ ∂volume ≤ (2 : ℝ≥0∞) ^ d * ⨍⁻ y in B, ‖f y‖ₑ ∂volume := by
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl hU_rect.volume_pos.ne')
      (.inl hU_rect.volume_ne_top)]
    calc ∫⁻ y in U, ‖f y‖ₑ ∂volume
        ≤ ∫⁻ y in B, ‖f y‖ₑ ∂volume := lintegral_mono_set hUB
      _ = volume B * ⨍⁻ y in B, ‖f y‖ₑ ∂volume :=
          (measure_mul_setLAverage _ hB_rect.volume_ne_top).symm
      _ ≤ ((2 : ℝ≥0∞) ^ d * volume U) * ⨍⁻ y in B, ‖f y‖ₑ ∂volume := by gcongr
      _ = ((2 : ℝ≥0∞) ^ d * ⨍⁻ y in B, ‖f y‖ₑ ∂volume) * volume U := by ring
  rw [← setLAverage_congr hUI_ae]
  refine havg.trans ?_
  gcongr
  exact setLAverage_centeredOpenBox_le_centeredStrongMaximal f hr

end CenteredMaximal

section Subadditive

variable {d : ℕ} {H : Type*} [TopologicalSpace H] [ESeminormedAddMonoid H]

private lemma setLAverage_enorm_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → H} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (s : Set α) :
    ⨍⁻ y in s, ‖(f + g) y‖ₑ ∂μ ≤ ⨍⁻ y in s, ‖f y‖ₑ ∂μ + ⨍⁻ y in s, ‖g y‖ₑ ∂μ := by
  calc ⨍⁻ y in s, ‖(f + g) y‖ₑ ∂μ
      ≤ ⨍⁻ y in s, (‖f y‖ₑ + ‖g y‖ₑ) ∂μ :=
        setLAverage_mono_ae _ (.of_forall fun y ↦ eNorm_add_le (f y) (g y))
    _ = ⨍⁻ y in s, ‖f y‖ₑ ∂μ + ⨍⁻ y in s, ‖g y‖ₑ ∂μ := by
        rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, lintegral_add_left' hf.restrict,
          ENNReal.add_div]

@[simp]
theorem centeredStrongMaximal_zero (x : Fin d → ℝ) :
    centeredStrongMaximal (0 : (Fin d → ℝ) → H) x = 0 := by
  simp [centeredStrongMaximal_def]

/-- Pointwise subadditivity of `centeredStrongMaximal`. Only the extended norm of the first
summand need be almost everywhere measurable. -/
theorem centeredStrongMaximal_add_le {f g : (Fin d → ℝ) → H}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) (x : Fin d → ℝ) :
    centeredStrongMaximal (f + g) x ≤ centeredStrongMaximal f x + centeredStrongMaximal g x :=
  centeredStrongMaximal_le fun _ hr ↦
    (setLAverage_enorm_add_le hf _).trans
      (add_le_add (setLAverage_centeredOpenBox_le_centeredStrongMaximal f hr)
        (setLAverage_centeredOpenBox_le_centeredStrongMaximal g hr))

/-- At the origin `0 ∈ ℝ^d`, `centeredStrongMaximal` of a constant `c` supported on `(-1, 1)^d`
equals `‖c‖ₑ`. -/
theorem centeredStrongMaximal_indicator_unitBox_const (c : H) :
    centeredStrongMaximal
      ((Set.univ.pi fun _ : Fin d ↦ Ioo (-1 : ℝ) 1).indicator fun _ ↦ c) 0 = ‖c‖ₑ := by
  set U : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Ioo (-1 : ℝ) 1
  set f : (Fin d → ℝ) → H := U.indicator fun _ ↦ c
  refine le_antisymm (centeredStrongMaximal_le_of_forall_le (fun y ↦ ?_) 0) ?_
  · by_cases hy : y ∈ U <;> simp [f, hy]
  · have hr : ∀ _ : Fin d, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
    have hU : (Set.univ.pi fun i ↦ Ioo ((0 : Fin d → ℝ) i - 1) ((0 : Fin d → ℝ) i + 1)) = U := by
      simp [U]
    have hUmeas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hUrect : IsAxisParallelRect d U := isAxisParallelRect_pi_Ioo fun _ ↦ by norm_num
    have havg : ⨍⁻ y in U, ‖f y‖ₑ ∂volume = ‖c‖ₑ := by
      rw [setLAverage_congr_fun hUmeas (g := fun _ ↦ ‖c‖ₑ)
        (fun y hy ↦ by simp [f, Set.indicator_of_mem hy])]
      exact setLAverage_const hUrect.volume_pos.ne' hUrect.volume_ne_top ‖c‖ₑ
    rw [← hU] at havg
    exact havg.ge.trans (setLAverage_centeredOpenBox_le_centeredStrongMaximal f hr)

/-- At the origin `0 ∈ ℝ^d`, `centeredStrongMaximal` of `1_{(-1, 1)^d}` equals `1`. -/
theorem centeredStrongMaximal_indicator_unitBox_one :
    centeredStrongMaximal
      ((Set.univ.pi fun _ : Fin d ↦ Ioo (-1 : ℝ) 1).indicator (1 : (Fin d → ℝ) → ℝ)) 0 = 1 := by
  simpa [Pi.one_def] using centeredStrongMaximal_indicator_unitBox_const (d := d) (1 : ℝ)

end Subadditive

end MeasureTheory
