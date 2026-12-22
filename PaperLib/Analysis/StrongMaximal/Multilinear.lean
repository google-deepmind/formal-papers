module

public import PaperLib.Analysis.StrongMaximal.DyadicGrid

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Multilinear Strong Maximal Operator

This module defines and establishes the basic API for the multilinear strong maximal operator of
Grafakos–Liu–Pérez–Torres (2011) on `ℝ^d` (`Fin d → ℝ`). Given `m : ℕ` target spaces
`F : Fin m → Type*` equipped with extended norms `[∀ j, ENorm (F j)]` and a tuple
`f : ∀ j, (Fin d → ℝ) → F j`, the multilinear strong maximal function is
`ℳ_{ℛ}(f)(x) = ⨆_{R ∈ ℛ, x ∈ R} ∏_{j = 0}^{m - 1} ⨍_R ‖f_j(y)‖ₑ dy`,
where `ℛ` is the family of continuous axis-parallel rectangles (`IsAxisParallelRect d R`).

## Main declarations

* `MeasureTheory.multilinearStrongMaximal`, `MeasureTheory.multilinearStrongMaximal_def`:
  definition of the multilinear strong maximal operator and its definitional unfolding lemma.
* `MeasureTheory.prod_setLAverage_le_multilinearStrongMaximal`,
  `MeasureTheory.multilinearStrongMaximal_le`,
  `MeasureTheory.lt_multilinearStrongMaximal_iff`: introduction, elimination, and strict
  superlevel characterizations.
* `MeasureTheory.lt_multilinearStrongMaximal_iff_open`,
  `MeasureTheory.lowerSemicontinuous_multilinearStrongMaximal`,
  `MeasureTheory.measurable_multilinearStrongMaximal`: open-rectangle superlevel
  characterization, lower semicontinuity, and unconditional Borel measurability.
* `MeasureTheory.multilinearStrongMaximal_mono_ae`,
  `MeasureTheory.multilinearStrongMaximal_congr_ae`,
  `MeasureTheory.multilinearStrongMaximal_enorm`: almost-everywhere monotonicity and norm
  congruence invariance.
* `MeasureTheory.multilinearStrongMaximal_le_prod_strongMaximal`,
  `MeasureTheory.multilinearStrongMaximal_le_prod_eLpNormEssSup`,
  `MeasureTheory.multilinearStrongMaximal_le_of_forall_le`: pointwise domination by the product
  of linear `strongMaximal` functions and `L^∞` bounds.
* `MeasureTheory.multilinearStrongMaximal_update_zero`,
  `MeasureTheory.multilinearStrongMaximal_add_le_of_update`: coordinate-wise zero annihilation
  and subadditivity.
* `MeasureTheory.multilinearStrongMaximal_one_eq_strongMaximal`,
  `MeasureTheory.multilinearStrongMaximal_two_le_mul`,
  `MeasureTheory.multilinearStrongMaximal_indicator_unitBox_zero`: specializations to `m = 1`
  and `m = 2`, together with the unit-box boundary benchmark at `0`.

## References

* Moyan Qin, Huoxiong Wu, Qingying Xue, *The limiting weak type behaviors and The lower bound
  for a new weak $L\log L$ type norm of strong maximal operators*, arXiv:2104.03497 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open Filter Metric Set
open scoped ENNReal Topology

section Helpers

private lemma volume_eq_ofReal_of_Ioo_subset_Icc {J : Set ℝ} {a b : ℝ}
    (hIoo : Ioo a b ⊆ J) (hIcc : J ⊆ Icc a b) :
    volume J = ENNReal.ofReal (b - a) :=
  le_antisymm ((measure_mono hIcc).trans_eq Real.volume_Icc)
    (Real.volume_Ioo.symm.trans_le (measure_mono hIoo))

private lemma setLAverage_enorm_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {H : Type*} [TopologicalSpace H] [ESeminormedAddMonoid H]
    {f g : α → H} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (s : Set α) :
    ⨍⁻ y in s, ‖(f + g) y‖ₑ ∂μ ≤ ⨍⁻ y in s, ‖f y‖ₑ ∂μ + ⨍⁻ y in s, ‖g y‖ₑ ∂μ := by
  calc ⨍⁻ y in s, ‖(f + g) y‖ₑ ∂μ
      ≤ ⨍⁻ y in s, (‖f y‖ₑ + ‖g y‖ₑ) ∂μ :=
        setLAverage_mono_ae _ (.of_forall fun y ↦ eNorm_add_le (f y) (g y))
    _ = ⨍⁻ y in s, ‖f y‖ₑ ∂μ + ⨍⁻ y in s, ‖g y‖ₑ ∂μ := by
        rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, lintegral_add_left' hf.restrict,
          ENNReal.add_div]

end Helpers

section Basic

variable {d m : ℕ} {F F' : Fin m → Type*} [∀ j, ENorm (F j)] [∀ j, ENorm (F' j)]

/-- The multilinear strong maximal operator of Grafakos–Liu–Pérez–Torres (2011) on `ℝ^d`
(`Fin d → ℝ`), taking the supremum of products of integral averages of `‖f j‖ₑ` over all
axis-parallel rectangles `R` containing `x`. -/
noncomputable def multilinearStrongMaximal (f : ∀ j, (Fin d → ℝ) → F j) (x : Fin d → ℝ) :
    ℝ≥0∞ :=
  ⨆ (R : Set (Fin d → ℝ)) (_ : IsAxisParallelRect d R) (_ : x ∈ R),
    ∏ j : Fin m, ⨍⁻ y in R, ‖f j y‖ₑ ∂volume

/-- Definitional unfolding of `multilinearStrongMaximal`. -/
theorem multilinearStrongMaximal_def (f : ∀ j, (Fin d → ℝ) → F j) (x : Fin d → ℝ) :
    multilinearStrongMaximal f x =
      ⨆ (R : Set (Fin d → ℝ)) (_ : IsAxisParallelRect d R) (_ : x ∈ R),
        ∏ j : Fin m, ⨍⁻ y in R, ‖f j y‖ₑ ∂volume := by
  rfl

/-- The product of integral averages of `‖f j‖ₑ` over any axis-parallel rectangle `R` containing
`x` is bounded by `multilinearStrongMaximal f x`. -/
theorem prod_setLAverage_le_multilinearStrongMaximal (f : ∀ j, (Fin d → ℝ) → F j)
    {R : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hR : IsAxisParallelRect d R) (hx : x ∈ R) :
    (∏ j : Fin m, ⨍⁻ y in R, ‖f j y‖ₑ ∂volume) ≤ multilinearStrongMaximal f x := by
  rw [multilinearStrongMaximal_def]
  exact le_iSup₂_of_le R hR
    (le_iSup (fun _ : x ∈ R ↦ ∏ j : Fin m, ⨍⁻ y in R, ‖f j y‖ₑ ∂volume) hx)

/-- Elimination rule for `multilinearStrongMaximal`. -/
theorem multilinearStrongMaximal_le {f : ∀ j, (Fin d → ℝ) → F j} {x : Fin d → ℝ} {a : ℝ≥0∞}
    (h : ∀ R, IsAxisParallelRect d R → x ∈ R →
      (∏ j : Fin m, ⨍⁻ y in R, ‖f j y‖ₑ ∂volume) ≤ a) :
    multilinearStrongMaximal f x ≤ a := by
  rw [multilinearStrongMaximal_def]
  exact iSup₂_le fun R hR ↦ iSup_le (h R hR)

/-- Characterization of strict lower bounds on `multilinearStrongMaximal`. -/
theorem lt_multilinearStrongMaximal_iff {f : ∀ j, (Fin d → ℝ) → F j} {x : Fin d → ℝ}
    {t : ℝ≥0∞} :
    t < multilinearStrongMaximal f x ↔
      ∃ R, IsAxisParallelRect d R ∧ x ∈ R ∧
        t < ∏ j : Fin m, ⨍⁻ y in R, ‖f j y‖ₑ ∂volume := by
  simp only [multilinearStrongMaximal_def, lt_iSup_iff, exists_prop]

/-- **Open-rectangle superlevel characterization.** `t < multilinearStrongMaximal f x` holds if
and only if there exists an open coordinate box `∏ᵢ Ioo (a i) (b i)` strictly containing `x` in
every coordinate (`a i < x i < b i`) on which the product of averages exceeds `t`. -/
theorem lt_multilinearStrongMaximal_iff_open {f : ∀ j, (Fin d → ℝ) → F j} {x : Fin d → ℝ}
    {t : ℝ≥0∞} :
    t < multilinearStrongMaximal f x ↔
      ∃ a b : Fin d → ℝ, (∀ i, a i < x i ∧ x i < b i) ∧
        t < ∏ j : Fin m,
          ⨍⁻ y in Set.univ.pi (fun i ↦ Ioo (a i) (b i)), ‖f j y‖ₑ ∂volume := by
  constructor
  · intro ht
    have ht_top : t ≠ ∞ := ne_top_of_lt ht
    obtain ⟨R, hR, hxR, hlt⟩ := lt_multilinearStrongMaximal_iff.mp ht
    obtain ⟨I, a, b, hab, rfl⟩ := isAxisParallelRect_iff_Ioo_Icc.mp hR
    have hvolR : volume (Set.univ.pi I) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
      rw [volume_pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦
        volume_eq_ofReal_of_Ioo_subset_Icc (hab i).2.1 (hab i).2.2
    set V : ℝ → ℝ≥0∞ := fun δ ↦ ENNReal.ofReal (∏ i : Fin d, (b i - a i + 2 * δ))
    have hV0 : V 0 = volume (Set.univ.pi I) := by
      rw [hvolR]
      simp only [V, mul_zero, add_zero]
      exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (sub_pos.mpr (hab i).1).le
    have hV0_pos : 0 < V 0 := hV0 ▸ hR.volume_pos
    have hV0_ne_top : V 0 ≠ ∞ := hV0 ▸ hR.volume_ne_top
    set Q : ℝ≥0∞ := ∏ j : Fin m, ∫⁻ y in Set.univ.pi I, ‖f j y‖ₑ ∂volume
    have hPQ : (∏ j : Fin m, ⨍⁻ y in Set.univ.pi I, ‖f j y‖ₑ ∂volume) * V 0 ^ m = Q := by
      simp_rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ← hV0]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        mul_comm ((V 0)⁻¹ ^ m) Q, mul_assoc, ← mul_pow,
        ENNReal.inv_mul_cancel hV0_pos.ne' hV0_ne_top, one_pow, mul_one]
    have hmul : t * V 0 ^ m < Q := by
      rw [← hPQ, mul_comm t, mul_comm _ (V 0 ^ m)]
      exact ENNReal.mul_lt_mul_right (ENNReal.pow_pos hV0_pos m).ne'
        (ENNReal.pow_ne_top hV0_ne_top) hlt
    have hVcont : Continuous V := ENNReal.continuous_ofReal.comp (by fun_prop)
    have hpowcont : Continuous (fun δ ↦ V δ ^ m) := (ENNReal.continuous_pow m).comp hVcont
    have htend : Tendsto (fun δ ↦ t * V δ ^ m) (𝓝 0) (𝓝 (t * V 0 ^ m)) :=
      ENNReal.Tendsto.const_mul (hpowcont.tendsto 0) (.inr ht_top)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (htend.eventually (isOpen_Iio.mem_nhds hmul))
    set δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    have hδ_lt : t * V δ ^ m < Q :=
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hε)
    refine ⟨fun i ↦ a i - δ, fun i ↦ b i + δ, fun i ↦ ?_, ?_⟩
    · have hxi : x i ∈ Icc (a i) (b i) := (hab i).2.2 (hxR i trivial)
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    · set U : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Ioo (a i - δ) (b i + δ)
      have hsub : Set.univ.pi I ⊆ U := Set.pi_mono fun i _ _ hy ↦ by
        have hy' := (hab i).2.2 hy
        exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
      have hvolU : volume U = V δ := by
        rw [Real.volume_pi_Ioo]
        simp only [V]
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by linarith [(hab i).1]]
        exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
      have hU_rect : IsAxisParallelRect d U :=
        isAxisParallelRect_pi_Ioo fun i ↦ by linarith [(hab i).1]
      have hVδ_pos : 0 < V δ := hvolU ▸ hU_rect.volume_pos
      have hVδ_ne_top : V δ ≠ ∞ := hvolU ▸ hU_rect.volume_ne_top
      have hdiv : t < Q / V δ ^ m :=
        (ENNReal.lt_div_iff_mul_lt (.inl (ENNReal.pow_pos hVδ_pos m).ne')
          (.inl (ENNReal.pow_ne_top hVδ_ne_top))).mpr hδ_lt
      refine hdiv.trans_le ?_
      have hQdiv : Q / V δ ^ m =
          ∏ j : Fin m, (∫⁻ y in Set.univ.pi I, ‖f j y‖ₑ ∂volume) / V δ := by
        symm
        simp_rw [ENNReal.div_eq_inv_mul]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.inv_pow, mul_comm ((V δ ^ m)⁻¹)]
      rw [hQdiv]
      refine Finset.prod_le_prod fun j _ ↦ ?_
      rw [setLAverage_eq, hvolU]
      exact ENNReal.div_le_div_right (lintegral_mono_set hsub) _
  · rintro ⟨a, b, hx, hlt⟩
    exact hlt.trans_le (prod_setLAverage_le_multilinearStrongMaximal f
      (isAxisParallelRect_pi_Ioo fun i ↦ (hx i).1.trans (hx i).2) fun i _ ↦ hx i)

/-- The multilinear strong maximal function `multilinearStrongMaximal f` is lower
semicontinuous on `ℝ^d` for every tuple `f` (with no measurability hypothesis on `f`). -/
theorem lowerSemicontinuous_multilinearStrongMaximal (f : ∀ j, (Fin d → ℝ) → F j) :
    LowerSemicontinuous (multilinearStrongMaximal f) := by
  intro x t ht
  obtain ⟨a, b, hx, hlt⟩ := lt_multilinearStrongMaximal_iff_open.mp ht
  have hopen : IsOpen (Set.univ.pi fun i ↦ Ioo (a i) (b i)) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  filter_upwards [hopen.mem_nhds (fun i _ ↦ hx i)] with z hz
  exact hlt.trans_le (prod_setLAverage_le_multilinearStrongMaximal f
    (isAxisParallelRect_pi_Ioo fun i ↦ (hx i).1.trans (hx i).2) hz)

/-- The multilinear strong maximal function `multilinearStrongMaximal f` is Borel measurable
for every tuple `f` (with no measurability hypothesis on `f`). -/
@[fun_prop]
theorem measurable_multilinearStrongMaximal (f : ∀ j, (Fin d → ℝ) → F j) :
    Measurable (multilinearStrongMaximal f) :=
  (lowerSemicontinuous_multilinearStrongMaximal f).measurable

/-- Pointwise monotonicity of `multilinearStrongMaximal` from coordinate-wise almost-everywhere
norm inequalities. -/
theorem multilinearStrongMaximal_mono_ae {f : ∀ j, (Fin d → ℝ) → F j}
    {g : ∀ j, (Fin d → ℝ) → F' j} (h : ∀ j, ∀ᵐ y ∂volume, ‖f j y‖ₑ ≤ ‖g j y‖ₑ)
    (x : Fin d → ℝ) :
    multilinearStrongMaximal f x ≤ multilinearStrongMaximal g x :=
  multilinearStrongMaximal_le fun _ hR hx ↦
    (Finset.prod_le_prod fun j _ ↦ setLAverage_mono_ae _ (h j)).trans
      (prod_setLAverage_le_multilinearStrongMaximal g hR hx)

/-- Almost-everywhere norm congruence invariance for `multilinearStrongMaximal`. -/
theorem multilinearStrongMaximal_congr_ae {f : ∀ j, (Fin d → ℝ) → F j}
    {g : ∀ j, (Fin d → ℝ) → F' j}
    (h : ∀ j, (fun y ↦ ‖f j y‖ₑ) =ᵐ[volume] fun y ↦ ‖g j y‖ₑ) :
    multilinearStrongMaximal f = multilinearStrongMaximal g :=
  funext fun x ↦ le_antisymm
    (multilinearStrongMaximal_mono_ae (fun j ↦ (h j).mono fun _ hy ↦ hy.le) x)
    (multilinearStrongMaximal_mono_ae (fun j ↦ (h j).mono fun _ hy ↦ hy.ge) x)

@[simp]
theorem multilinearStrongMaximal_enorm (f : ∀ j, (Fin d → ℝ) → F j) :
    multilinearStrongMaximal (fun j y ↦ ‖f j y‖ₑ) = multilinearStrongMaximal f :=
  multilinearStrongMaximal_congr_ae fun _ ↦ .of_forall fun _ ↦ by simp

/-- Pointwise domination of the multilinear strong maximal operator by the product of the
linear strong maximal operators `strongMaximal (f j)`. -/
theorem multilinearStrongMaximal_le_prod_strongMaximal (f : ∀ j, (Fin d → ℝ) → F j)
    (x : Fin d → ℝ) :
    multilinearStrongMaximal f x ≤ ∏ j : Fin m, strongMaximal (f j) x :=
  multilinearStrongMaximal_le fun _ hR hx ↦
    Finset.prod_le_prod fun j _ ↦ setLAverage_le_strongMaximal (f j) hR hx

/-- `multilinearStrongMaximal f` is bounded pointwise by the product of the `L^∞` essential
suprema of the coordinate functions `f j`. -/
theorem multilinearStrongMaximal_le_prod_eLpNormEssSup (f : ∀ j, (Fin d → ℝ) → F j)
    (x : Fin d → ℝ) :
    multilinearStrongMaximal f x ≤ ∏ j : Fin m, eLpNormEssSup (f j) volume :=
  (multilinearStrongMaximal_le_prod_strongMaximal f x).trans
    (Finset.prod_le_prod fun j _ ↦ strongMaximal_le_eLpNormEssSup (f j) x)

/-- Pointwise `L^∞` bound for `multilinearStrongMaximal`. -/
theorem multilinearStrongMaximal_le_of_forall_le (f : ∀ j, (Fin d → ℝ) → F j) {b : Fin m → ℝ≥0∞}
    (h : ∀ j y, ‖f j y‖ₑ ≤ b j) (x : Fin d → ℝ) :
    multilinearStrongMaximal f x ≤ ∏ j : Fin m, b j :=
  (multilinearStrongMaximal_le_prod_strongMaximal f x).trans
    (Finset.prod_le_prod fun j _ ↦ strongMaximal_le_of_forall_le (h j) x)

end Basic

section Subadditive

variable {d m : ℕ} {H : Type*} [TopologicalSpace H] [ESeminormedAddMonoid H]

@[simp]
theorem multilinearStrongMaximal_update_zero (f : Fin m → (Fin d → ℝ) → H) (j : Fin m)
    (x : Fin d → ℝ) :
    multilinearStrongMaximal (Function.update f j 0) x = 0 := by
  refine le_antisymm (multilinearStrongMaximal_le fun R _ _ ↦ ?_) zero_le
  exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ j) (by simp))

/-- Coordinate-wise subadditivity of `multilinearStrongMaximal`: updating the `j`-th coordinate
by `g₁ + g₂` is bounded pointwise by the sum of the evaluations at `g₁` and `g₂`. Only the
extended norm of `g₁` need be almost everywhere measurable. -/
theorem multilinearStrongMaximal_add_le_of_update (f : Fin m → (Fin d → ℝ) → H) (j : Fin m)
    {g₁ g₂ : (Fin d → ℝ) → H} (hg₁ : AEMeasurable (fun y ↦ ‖g₁ y‖ₑ) volume) (x : Fin d → ℝ) :
    multilinearStrongMaximal (Function.update f j (g₁ + g₂)) x ≤
      multilinearStrongMaximal (Function.update f j g₁) x +
        multilinearStrongMaximal (Function.update f j g₂) x := by
  refine multilinearStrongMaximal_le fun R hR hx ↦ ?_
  have hsplit (g : (Fin d → ℝ) → H) :
      (∏ i : Fin m, ⨍⁻ y in R, ‖Function.update f j g i y‖ₑ ∂volume) =
        (⨍⁻ y in R, ‖g y‖ₑ ∂volume) *
          ∏ i ∈ Finset.univ.erase j, ⨍⁻ y in R, ‖f i y‖ₑ ∂volume := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  calc ∏ i : Fin m, ⨍⁻ y in R, ‖Function.update f j (g₁ + g₂) i y‖ₑ ∂volume
      = (⨍⁻ y in R, ‖(g₁ + g₂) y‖ₑ ∂volume) *
          ∏ i ∈ Finset.univ.erase j, ⨍⁻ y in R, ‖f i y‖ₑ ∂volume := hsplit (g₁ + g₂)
    _ ≤ (⨍⁻ y in R, ‖g₁ y‖ₑ ∂volume + ⨍⁻ y in R, ‖g₂ y‖ₑ ∂volume) *
          ∏ i ∈ Finset.univ.erase j, ⨍⁻ y in R, ‖f i y‖ₑ ∂volume := by
        gcongr
        exact setLAverage_enorm_add_le hg₁ R
    _ = (∏ i : Fin m, ⨍⁻ y in R, ‖Function.update f j g₁ i y‖ₑ ∂volume) +
          (∏ i : Fin m, ⨍⁻ y in R, ‖Function.update f j g₂ i y‖ₑ ∂volume) := by
        rw [add_mul, hsplit g₁, hsplit g₂]
    _ ≤ multilinearStrongMaximal (Function.update f j g₁) x +
          multilinearStrongMaximal (Function.update f j g₂) x :=
        add_le_add (prod_setLAverage_le_multilinearStrongMaximal _ hR hx)
          (prod_setLAverage_le_multilinearStrongMaximal _ hR hx)

end Subadditive

section Specializations

/-- In the `1`-linear case (`m = 1`), `multilinearStrongMaximal` coincides with the linear
strong maximal operator `strongMaximal`. -/
theorem multilinearStrongMaximal_one_eq_strongMaximal {d : ℕ} {F : Type*} [ENorm F]
    (f : Fin 1 → (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    multilinearStrongMaximal f x = strongMaximal (f 0) x := by
  simp [multilinearStrongMaximal_def, strongMaximal_def]

/-- In the bilinear case (`m = 2`), `multilinearStrongMaximal ![f, g] x` is bounded pointwise by
the product `strongMaximal f x * strongMaximal g x`. -/
theorem multilinearStrongMaximal_two_le_mul {d : ℕ} {F : Type*} [ENorm F]
    (f g : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    multilinearStrongMaximal ![f, g] x ≤ strongMaximal f x * strongMaximal g x := by
  simpa [Fin.prod_univ_two] using multilinearStrongMaximal_le_prod_strongMaximal ![f, g] x

/-- At the corner `0 ∈ ℝ^d` of the open unit box `(0, 1)^d`, the `m`-linear strong maximal
function of the constant tuple `fun _ : Fin m ↦ 1_{(0, 1)^d}` equals `1`. -/
theorem multilinearStrongMaximal_indicator_unitBox_zero {d m : ℕ} :
    multilinearStrongMaximal
      (fun _ : Fin m ↦ (Set.univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1).indicator
        (1 : (Fin d → ℝ) → ℝ)) 0 = 1 := by
  set U : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1
  set R : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Ico (0 : ℝ) 1
  set u : (Fin d → ℝ) → ℝ := U.indicator 1
  refine le_antisymm ?_ ?_
  · calc multilinearStrongMaximal (fun _ : Fin m ↦ u) 0
        ≤ ∏ _ : Fin m, strongMaximal u 0 :=
          multilinearStrongMaximal_le_prod_strongMaximal (fun _ : Fin m ↦ u) 0
      _ = 1 := by simp [u, U, strongMaximal_indicator_unitBox_zero]
  · have hR : IsAxisParallelRect d R := isAxisParallelRect_pi_Ico fun _ ↦ zero_lt_one
    have h0R : (0 : Fin d → ℝ) ∈ R := fun _ _ ↦ ⟨le_rfl, zero_lt_one⟩
    have hUmeas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hvolU : volume U = 1 := by simp [U, Real.volume_pi_Ioo]
    have hvolR : volume R = 1 := by simp [R, Real.volume_pi_Ico]
    have hae : U =ᵐ[volume] R :=
      ae_eq_of_subset_of_measure_ge (Set.pi_mono fun _ _ ↦ Ioo_subset_Ico_self)
        (by rw [hvolU, hvolR]) hUmeas.nullMeasurableSet hR.volume_ne_top
    have havg : ⨍⁻ y in R, ‖u y‖ₑ ∂volume = 1 := by
      rw [← setLAverage_congr hae, setLAverage_congr_fun hUmeas
        (g := fun _ ↦ (1 : ℝ≥0∞)) (fun y hy ↦ by simp [u, Set.indicator_of_mem hy])]
      exact setLAverage_one (by rw [hvolU]; exact one_ne_zero)
        (by rw [hvolU]; exact ENNReal.one_ne_top)
    calc (1 : ℝ≥0∞) = ∏ _ : Fin m, ⨍⁻ y in R, ‖u y‖ₑ ∂volume := by simp [havg]
      _ ≤ multilinearStrongMaximal (fun _ : Fin m ↦ u) 0 :=
          prod_setLAverage_le_multilinearStrongMaximal (fun _ : Fin m ↦ u) hR h0R

end Specializations

end MeasureTheory
